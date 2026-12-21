// Тайный Санта · Гимназия Шамалган — сервер для Render.
// Без DATABASE_URL хранит данные в файле data.json (для проверки).
// С DATABASE_URL (Neon / любой Postgres) — в таблице docs.
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');
const crypto = require('crypto');

const PORT = +process.env.PORT || 8790;
const ADMIN_KEY = process.env.ADMIN_KEY || '';
const PUB = path.join(__dirname, 'public');
const MAX_BODY = 256 * 1024;

/* ---------------- storage ---------------- */
const parentOf = p => p.slice(0, p.lastIndexOf('/'));
const leafOf = p => p.slice(p.lastIndexOf('/') + 1);

function fileStore() {
  const F = process.env.DATA_FILE || path.join(__dirname, 'data.json');
  let data = {};
  try { data = JSON.parse(fs.readFileSync(F, 'utf8')); } catch (e) {}
  let t = null;
  const save = () => { clearTimeout(t); t = setTimeout(() => fs.writeFile(F + '.tmp', JSON.stringify(data), e => { if (!e) fs.rename(F + '.tmp', F, () => {}); }), 150); };
  return {
    kind: 'file',
    async get(p) { return data[p] ?? null; },
    async list(c) { return Object.keys(data).filter(k => parentOf(k) === c).map(k => ({ id: leafOf(k), data: data[k] })); },
    async put(p, v) { data[p] = v; save(); },
    async del(p) { delete data[p]; save(); },
    async delTree(p) { const out = []; for (const k of Object.keys(data)) if (k === p || k.startsWith(p + '/')) { delete data[k]; out.push(k); } save(); return out; },
  };
}

function pgStore(url) {
  const { Pool } = require('pg');
  const pool = new Pool({ connectionString: url, ssl: /localhost|127\.0\.0\.1/.test(url) ? false : { rejectUnauthorized: false }, max: 5 });
  const ready = pool.query(`create table if not exists docs(
      path text primary key, parent text not null, data jsonb not null, updated timestamptz not null default now());
    create index if not exists docs_parent on docs(parent);`);
  return {
    kind: 'postgres',
    ready,
    async get(p) { await ready; const r = await pool.query('select data from docs where path=$1', [p]); return r.rows[0]?.data ?? null; },
    async list(c) { await ready; const r = await pool.query('select path,data from docs where parent=$1', [c]); return r.rows.map(x => ({ id: leafOf(x.path), data: x.data })); },
    async put(p, v) { await ready; await pool.query('insert into docs(path,parent,data) values($1,$2,$3) on conflict(path) do update set data=excluded.data, updated=now()', [p, parentOf(p), v]); },
    async del(p) { await ready; await pool.query('delete from docs where path=$1', [p]); },
    async delTree(p) { await ready; const r = await pool.query("delete from docs where path=$1 or path like $2 returning path", [p, p.replace(/[%_\\]/g, '\\$&') + '/%']); return r.rows.map(x => x.path); },
  };
}

const DB = process.env.DATABASE_URL ? pgStore(process.env.DATABASE_URL) : fileStore();

/* ---------------- auth ---------------- */
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const rid = n => crypto.randomBytes(n).toString('base64url');
const okSeg = s => /^[A-Za-z0-9_-]{1,80}$/.test(s);
const okPath = p => typeof p === 'string' && p.length < 300 && p.split('/').every(okSeg);
const safeEq = (a, b) => { const x = Buffer.from(String(a)), y = Buffer.from(String(b)); return x.length === y.length && crypto.timingSafeEqual(x, y); };

async function who(req) {
  const a = /^Bearer ([A-Za-z0-9_-]+)\.([A-Za-z0-9_-]+)$/.exec(req.headers.authorization || '');
  let uid = null;
  if (a) { const rec = await DB.get('_auth/' + a[1]); if (rec && safeEq(rec.h, sha(a[2]))) uid = a[1]; }
  const isAdmin = !!ADMIN_KEY && !!req.headers['x-admin'] && safeEq(req.headers['x-admin'], ADMIN_KEY);
  return { uid, isAdmin };
}

/* ---------------- access rules ----------------
 games/{g}                 read: все; создать: любой; менять/удалить: организатор или админ
 games/{g}/members/{u}     read: все; писать: сам участник u, организатор, админ
 games/{g}/out/{u}         read: все (зашифровано); писать: организатор, админ
 data/users/{u}/...        только сам u
 site/settings, site/admin read: все; писать: админ
 site/adminPriv            только админ
 _auth/...                 никому                                    */
async function canRead(p, me) {
  const s = p.split('/');
  if (s[0] === '_auth') return false;
  if (s[0] === 'data') return s[1] === 'users' && !!me.uid && s[2] === me.uid;
  if (s[0] === 'site') return s[1] !== 'adminPriv' || me.isAdmin;
  return s[0] === 'games';
}
async function canWrite(p, me, next, method) {
  const s = p.split('/');
  if (me.isAdmin && s[0] !== '_auth') return true;
  if (!me.uid) return false;
  if (s[0] === 'data') return s[1] === 'users' && s[2] === me.uid && s.length >= 4;
  if (s[0] !== 'games' || s.length < 2) return false;
  const g = await DB.get('games/' + s[1]);
  const owner = g ? g.owner === me.uid : false;
  if (s.length === 2) {
    if (g) return owner;
    if (!next || next.owner !== me.uid) return false;
    const set = await DB.get('site/settings');
    return !(set && set.lockCreate);
  }
  if (!g) return false;
  if (s.length === 4 && s[2] === 'members') return owner || (s[3] === me.uid && (g.status === 'open' || (method === 'DELETE' && g.status !== 'drawn')));
  if (s.length === 4 && s[2] === 'out') return owner;
  return false;
}

const locks = new Map();
function withLock(k, fn) { const prev = locks.get(k) || Promise.resolve(); const next = prev.then(fn, fn); locks.set(k, next.catch(() => {})); return next; }

/* ---------------- live updates (SSE) ---------------- */
const clients = new Set();
function emit(p) {
  const s = p.split('/');
  const line = 'data: ' + JSON.stringify({ p }) + '\n\n';
  for (const c of clients) {
    if (s[0] === 'data' && s[2] !== c.uid) continue;
    if (s[0] === 'site' && s[1] === 'adminPriv') continue;
    c.res.write(line);
  }
}
setInterval(() => { for (const c of clients) c.res.write(': ping\n\n'); }, 25000);

/* ---------------- http ---------------- */
const MIME = { '.html': 'text/html; charset=utf-8', '.webp': 'image/webp', '.png': 'image/png', '.svg': 'image/svg+xml', '.js': 'text/javascript', '.css': 'text/css', '.ico': 'image/x-icon', '.json': 'application/json' };
const cache = new Map();
function fileBuf(f) {
  const st = fs.statSync(f);
  const c = cache.get(f);
  if (c && c.m === st.mtimeMs) return c;
  let raw = fs.readFileSync(f);
  if (f.endsWith('index.html')) raw = Buffer.from(raw.toString('utf8').replace('<!--SS_API-->', '<script>window.SS_API=1</script>'));
  const e = { m: st.mtimeMs, raw, gz: /\.(html|js|css|svg|json)$/.test(f) ? zlib.gzipSync(raw, { level: 9 }) : null, etag: '"' + sha(raw).slice(0, 16) + '"' };
  cache.set(f, e);
  return e;
}
function send(res, code, obj) { const b = JSON.stringify(obj); res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' }); res.end(b); }
function body(req) {
  return new Promise((ok, bad) => {
    let n = 0; const ch = [];
    req.on('data', d => { n += d.length; if (n > MAX_BODY) { bad(Object.assign(new Error('Слишком много данных'), { code: 413 })); req.destroy(); } else ch.push(d); });
    req.on('end', () => { try { ok(ch.length ? JSON.parse(Buffer.concat(ch).toString('utf8')) : null); } catch (e) { bad(Object.assign(new Error('Плохой JSON'), { code: 400 })); } });
    req.on('error', bad);
  });
}
const hits = new Map();
function limited(ip) { const now = Date.now(); let h = hits.get(ip); if (!h || now - h.t > 60000) { h = { t: now, n: 0 }; hits.set(ip, h); } return ++h.n > 600; }
setInterval(() => hits.clear(), 300000);

async function api(req, res, u) {
  const ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
  if (limited(ip)) return send(res, 429, { error: 'Слишком часто. Подожди минуту.' });
  const r = u.pathname;
  if (r === '/api/health') return send(res, 200, { ok: true, store: DB.kind });
  if (r === '/api/register' && req.method === 'POST') {
    const uid = rid(12), token = rid(24);
    await DB.put('_auth/' + uid, { h: sha(token), t: Date.now() });
    return send(res, 200, { uid, token });
  }
  const me = await who(req);
  if (r === '/api/me') return send(res, 200, { uid: me.uid, isAdmin: me.isAdmin, adminSet: !!ADMIN_KEY, store: DB.kind });
  if (r === '/api/events') {
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache, no-transform', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
    res.write('retry: 2000\n\n');
    const c = { res, uid: (await who({ headers: { authorization: 'Bearer ' + (u.searchParams.get('a') || '') } })).uid };
    clients.add(c); req.on('close', () => clients.delete(c));
    return;
  }
  if (r === '/api/list') {
    const c = u.searchParams.get('c');
    if (!okPath(c) || !(await canRead(c + '/x', me))) return send(res, 403, { error: 'Нет доступа' });
    return send(res, 200, (await DB.list(c)).map(d => ({ ...d.data, _id: d.id })));
  }
  if (r === '/api/doc') {
    const p = u.searchParams.get('p');
    if (!okPath(p)) return send(res, 400, { error: 'Плохой путь' });
    if (req.method === 'GET') {
      if (!(await canRead(p, me))) return send(res, 403, { error: 'Нет доступа' });
      const d = await DB.get(p);
      return send(res, 200, { data: d });
    }
    const v = req.method === 'DELETE' ? null : await body(req);
    if (req.method !== 'DELETE' && (!v || typeof v !== 'object' || Array.isArray(v))) return send(res, 400, { error: 'Нужен объект' });
    if (!(await canWrite(p, me, v, req.method))) return send(res, 403, { error: 'Нет прав на это действие' });
    if (req.method === 'PUT') await DB.put(p, v);
    else if (req.method === 'PATCH') { const cur = await DB.get(p); if (!cur) return send(res, 404, { error: 'Нет такого' }); await DB.put(p, { ...cur, ...v }); }
    else if (req.method === 'DELETE') await DB.del(p);
    else return send(res, 405, { error: 'Метод не поддерживается' });
    emit(p);
    return send(res, 200, { ok: true });
  }
  if (r === '/api/join' && req.method === 'POST') {
    const b = await body(req);
    if (!me.uid) return send(res, 401, { error: 'Нет входа, обнови страницу' });
    if (!b || !okSeg(String(b.gid || '')) || !b.m || typeof b.m !== 'object') return send(res, 400, { error: 'Плохой запрос' });
    const out = await withLock('g' + b.gid, async () => {
      const g = await DB.get('games/' + b.gid);
      if (!g) return [404, { error: 'Игра удалена' }];
      if (g.status !== 'open') return [409, { error: 'Набор уже закрыт' }];
      const mp = 'games/' + b.gid + '/members/' + me.uid;
      const cur = await DB.get(mp);
      if (!cur && g.max) { const n = (await DB.list('games/' + b.gid + '/members')).length; if (n >= g.max) return [409, { error: 'Все места уже заняты' }]; }
      const m = { ...(cur || {}), ...b.m, uid: me.uid, joined: cur?.joined || Date.now() };
      for (const k of ['name', 'cls', 'wish']) m[k] = String(m[k] || '').slice(0, k === 'wish' ? 300 : 40);
      if (!m.name.trim()) return [400, { error: 'Напиши имя' }];
      await DB.put(mp, m); emit(mp);
      return [200, { ok: true }];
    });
    return send(res, out[0], out[1]);
  }
  if (r === '/api/batch' && req.method === 'POST') {
    const b = await body(req);
    const ops = Array.isArray(b?.ops) ? b.ops : null;
    if (!ops || !ops.length || ops.length > 300) return send(res, 400, { error: 'Плохой запрос' });
    for (const o of ops) {
      if (!okPath(o.p) || !['PUT', 'PATCH', 'DELETE', 'DELTREE'].includes(o.m)) return send(res, 400, { error: 'Плохой запрос' });
      if ((o.m === 'PUT' || o.m === 'PATCH') && (!o.v || typeof o.v !== 'object' || Array.isArray(o.v))) return send(res, 400, { error: 'Нужен объект' });
      if (o.m === 'DELTREE' && !/^games\/[^/]+$/.test(o.p)) return send(res, 400, { error: 'Так удалять нельзя' });
      if (!(await canWrite(o.p, me, o.v, o.m === 'DELTREE' ? 'DELETE' : o.m))) return send(res, 403, { error: 'Нет прав на это действие' });
    }
    const changed = [];
    for (const o of ops) {
      if (o.m === 'PUT') { await DB.put(o.p, o.v); changed.push(o.p); }
      else if (o.m === 'PATCH') { const cur = await DB.get(o.p); if (cur) { await DB.put(o.p, { ...cur, ...o.v }); changed.push(o.p); } }
      else if (o.m === 'DELETE') { await DB.del(o.p); changed.push(o.p); }
      else changed.push(...(await DB.delTree(o.p)));
    }
    [...new Set(changed)].forEach(emit);
    return send(res, 200, { ok: true });
  }
  send(res, 404, { error: 'Нет такого адреса' });
}

http.createServer(async (req, res) => {
  const u = new URL(req.url, 'http://x');
  try {
    if (u.pathname.startsWith('/api/')) return await api(req, res, u);
    let f = path.normalize(path.join(PUB, decodeURIComponent(u.pathname === '/' ? '/index.html' : u.pathname)));
    if (!f.startsWith(PUB) || !fs.existsSync(f) || fs.statSync(f).isDirectory()) f = path.join(PUB, 'index.html');
    const e = fileBuf(f);
    const isHtml = f.endsWith('.html');
    const h = { 'Content-Type': MIME[path.extname(f)] || 'application/octet-stream', ETag: e.etag, 'Cache-Control': isHtml ? 'no-cache' : 'public, max-age=604800', 'X-Content-Type-Options': 'nosniff' };
    if (req.headers['if-none-match'] === e.etag) { res.writeHead(304, h); return res.end(); }
    if (e.gz && /\bgzip\b/.test(req.headers['accept-encoding'] || '')) { h['Content-Encoding'] = 'gzip'; h.Vary = 'Accept-Encoding'; res.writeHead(200, h); return res.end(e.gz); }
    res.writeHead(200, h); res.end(e.raw);
  } catch (err) {
    if (!res.headersSent) send(res, err.code >= 400 && err.code < 500 ? err.code : 500, { error: err.code ? err.message : 'Ошибка сервера' });
    if (!err.code) console.error(err);
  }
}).listen(PORT, () => {
  if (process.env.RENDER_EXTERNAL_URL && process.env.KEEP_AWAKE !== '0') setInterval(() => fetch(process.env.RENDER_EXTERNAL_URL + '/api/health').catch(() => {}), 10 * 60 * 1000);
  console.log(`Тайный Санта: http://localhost:${PORT} · хранилище: ${DB.kind}${ADMIN_KEY ? '' : ' · ADMIN_KEY не задан, админка выключена'}`);
});
