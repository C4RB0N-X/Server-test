'use strict';
// Player accounts: a username and password that carry one pilot (rank, clan, CV) and one save between devices.
// Requests are plain HTTPS: POST /account with a JSON body { op, ... }.
//
// Accounts must outlive a restart, and Render's free plan wipes the disk on every restart. So they are only
// switched on when there is somewhere lasting to keep them:
//   UPSTASH_REDIS_REST_URL + UPSTASH_REDIS_REST_TOKEN   a free Upstash Redis database, or
//   DATA_DIR                                            a folder on a paid Render disk.
// Without either, a server on Render answers "accounts-off" instead of taking sign-ups it would lose.
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');

const BODY_MAX = 700 * 1024, SAVE_MAX = 400 * 1024;
const SESSIONS_MAX = 10, SESSION_MS = 180 * 864e5;
const now = () => Date.now();
const sha = t => crypto.createHash('sha256').update(t).digest('hex');
class Refusal extends Error { constructor(code, msg, status) { super(msg); this.code = code; this.status = status || 400; } }

// ---------------------------------------------------------------------------
// Storage
// ---------------------------------------------------------------------------
function redisStore(url, token) {
  const run = async (...cmd) => {
    const ctl = new AbortController(), timer = setTimeout(() => ctl.abort(), 9000);
    try {
      const r = await fetch(url, { method: 'POST', headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' }, body: JSON.stringify(cmd), signal: ctl.signal });
      const d = await r.json();
      if (!r.ok || d.error) throw new Error(d.error || `status ${r.status}`);
      return d.result;
    } finally { clearTimeout(timer); }
  };
  return {
    kind: 'upstash',
    get: async k => { const v = await run('GET', `ce:${k}`); return v ? JSON.parse(v) : null; },
    set: async (k, v) => { await run('SET', `ce:${k}`, JSON.stringify(v)); },
    add: async (k, v) => (await run('SET', `ce:${k}`, JSON.stringify(v), 'NX')) === 'OK',
    del: async k => { await run('DEL', `ce:${k}`); }
  };
}
function fileStore(dir) {
  fs.mkdirSync(dir, { recursive: true });
  const file = k => path.join(dir, `${k.split(':')[0]}-${sha(k).slice(0, 40)}.json`), fsp = fs.promises;
  return {
    kind: 'disk',
    get: async k => { let t; try { t = await fsp.readFile(file(k), 'utf8'); } catch (e) { if (e.code === 'ENOENT') return null; throw e; } return JSON.parse(t); },
    set: async (k, v) => { const f = file(k), tmp = `${f}.${crypto.randomBytes(4).toString('hex')}.tmp`; await fsp.writeFile(tmp, JSON.stringify(v)); await fsp.rename(tmp, f); },
    add: async (k, v) => { try { await fsp.writeFile(file(k), JSON.stringify(v), { flag: 'wx' }); return true; } catch (e) { if (e.code === 'EEXIST') return false; throw e; } },
    del: async k => { try { await fsp.unlink(file(k)); } catch (e) { if (e.code !== 'ENOENT') throw e; } }
  };
}
function pickStore(env) {
  if (env.UPSTASH_REDIS_REST_URL && env.UPSTASH_REDIS_REST_TOKEN) return redisStore(env.UPSTASH_REDIS_REST_URL.replace(/\/+$/, ''), env.UPSTASH_REDIS_REST_TOKEN);
  if (env.DATA_DIR) return fileStore(path.join(env.DATA_DIR, 'accounts'));
  if (env.RENDER || env.RENDER_SERVICE_ID) return null;
  return fileStore(path.join(__dirname, 'data', 'accounts'));   // your own computer
}

// ---------------------------------------------------------------------------
// Passwords. scrypt is slow on purpose; two at a time keeps matches smooth.
// ---------------------------------------------------------------------------
let hashing = 0; const hashQueue = [];
async function scrypt(secret, salt) {
  if (hashing >= 2) { if (hashQueue.length > 40) throw new Refusal('busy', 'The server is busy. Try again in a moment.', 503); await new Promise(r => hashQueue.push(r)); }
  hashing++;
  try { return await new Promise((ok, no) => crypto.scrypt(secret.normalize('NFKC'), salt, 32, { N: 16384, r: 8, p: 1 }, (e, k) => (e ? no(e) : ok(k.toString('hex'))))); }
  finally { hashing--; const next = hashQueue.shift(); if (next) next(); }
}
async function seal(secret) { const salt = crypto.randomBytes(16).toString('hex'); return { salt, hash: await scrypt(secret, salt) }; }
const NOBODY = { salt: '00'.repeat(16), hash: '00'.repeat(32) };
async function matches(secret, rec) { const h = await scrypt(secret, (rec || NOBODY).salt); return crypto.timingSafeEqual(Buffer.from(h), Buffer.from((rec || NOBODY).hash)) && !!rec; }
const RECOVERY_LETTERS = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
function recoveryCode() { let s = ''; while (s.length < 20) { const b = crypto.randomBytes(1)[0]; if (b < 248) s += RECOVERY_LETTERS[b % 31]; } return s.match(/.{5}/g).join('-'); }
const plainCode = c => String(c || '').toUpperCase().replace(/[^A-Z0-9]/g, '');

// ---------------------------------------------------------------------------
// Limits, so nobody can guess passwords or fill the database
// ---------------------------------------------------------------------------
const hits = new Map();
function limit(key, max, ms, msg) {
  const t = now(), h = hits.get(key);
  if (!h || t > h.until) { hits.set(key, { n: 1, until: t + ms }); return; }
  if (++h.n > max) throw new Refusal('slow-down', msg || `Too many tries. Wait ${Math.max(1, Math.ceil((h.until - t) / 60000))} min and try again.`, 429);
}
setInterval(() => { const t = now(); for (const [k, h] of hits) if (t > h.until) hits.delete(k); }, 60000).unref();
// One change at a time per account.
const locks = new Map();
async function alone(key, fn) {
  const before = locks.get(key) || Promise.resolve(); let free; const mine = new Promise(r => { free = r; }), chain = before.then(() => mine); locks.set(key, chain);
  await before; try { return await fn(); } finally { free(); if (locks.get(key) === chain) locks.delete(key); }
}

// ---------------------------------------------------------------------------
// Operations
// ---------------------------------------------------------------------------
function create(core, env = process.env) {
  let db = null, why = '';
  try { db = pickStore(env); } catch (e) { why = e.message; }
  const { backupFor, backupRead, restoreFromBackup, profileId, store } = core._backup;
  const nameOf = m => { const u = String(m.user || '').trim(); if (!/^[A-Za-z0-9_-]{3,16}$/.test(u)) throw new Refusal('bad-user', 'Usernames are 3–16 letters, numbers, _ or -.'); return u; };
  const passOf = p => { if (typeof p !== 'string' || p.length < 8 || p.length > 128) throw new Refusal('bad-pass', 'Passwords need 8–128 characters.'); return p; };
  const saveOf = s => {
    if (typeof s !== 'string' || !s) throw new Refusal('bad-save', 'That save could not be read.'); if (Buffer.byteLength(s) > SAVE_MAX) throw new Refusal('too-big', 'This save is too large to store.', 413);
    let d; try { d = JSON.parse(s); } catch (e) { d = null; }
    if (!d || typeof d !== 'object' || Array.isArray(d) || !Object.keys(d).every(k => /^redliner-/.test(k) && typeof d[k] === 'string')) throw new Refusal('bad-save', 'That save could not be read.');
    return zlib.deflateRawSync(Buffer.from(s)).toString('base64');
  };
  const openSave = z => zlib.inflateRawSync(Buffer.from(z, 'base64'), { maxOutputLength: SAVE_MAX * 2 }).toString('utf8');
  // The freshest signed copy of this pilot's rank and clan: the running server's own, or the one kept with the account.
  function pilotCopy(key, kept, offered) {
    const pid = profileId(key), at = b => { const d = b && backupRead(b); return d && d.pid === pid ? d.at || 1 : 0; };
    const best = at(offered) > at(kept) ? offered : at(kept) ? kept : '';
    if (!store.data.profiles[pid] && best) restoreFromBackup(pid, backupRead(best));
    return store.data.profiles[pid] ? backupFor(store.data.profiles[pid]) : best;
  }
  function newSession(a) {
    const token = crypto.randomBytes(32).toString('hex'), t = now();
    a.sessions = a.sessions.filter(s => t - s.at < SESSION_MS).sort((x, y) => y.at - x.at).slice(0, SESSIONS_MAX - 1); a.sessions.push({ h: sha(token), at: t }); return token;
  }
  async function signedIn(m) {
    const id = nameOf(m).toLowerCase(), a = await db.get(`acct:${id}`), h = typeof m.token === 'string' ? sha(m.token) : '', s = a && a.sessions.find(x => x.h === h);
    if (!s || now() - s.at > SESSION_MS) throw new Refusal('signed-out', 'You have been logged out on this device. Log in again.', 401);
    if (now() - s.at > 864e5) { s.at = now(); await db.set(`acct:${id}`, a); }
    return { id, a, s };
  }
  // What a device needs to become this pilot.
  async function handover(id, a) { const v = await db.get(`save:${id}`); return { rev: v ? v.rev : 0, at: v ? v.at : 0, save: v ? openSave(v.z) : '', key: a.key, backup: pilotCopy(a.key, v && v.backup) }; }

  const OPS = {
    async signup(m, ip) {
      const user = nameOf(m), id = user.toLowerCase(), pass = passOf(m.pass), z = saveOf(m.save);
      if (typeof m.key !== 'string' || !/^[a-f0-9]{32,64}$/.test(m.key)) throw new Refusal('bad-key', 'This device has no pilot yet. Reload the game and try again.');
      limit(`new|${ip}`, 15, 36e5, 'Too many new accounts from this connection. Try again in an hour.');
      return alone(id, async () => {
        const code = recoveryCode(), a = { user, created: now(), key: m.key, pass: await seal(pass), code: await seal(plainCode(code)), sessions: [] }, token = newSession(a), pilot = `pilot:${profileId(m.key)}`;
        if (!await db.add(`acct:${id}`, a)) throw new Refusal('taken', 'That username is taken.');
        try {
          if (!await db.add(pilot, { id })) {
            const owner = await db.get(pilot); if (owner && owner.id !== id && await db.get(`acct:${owner.id}`)) throw new Refusal('has-account', 'This pilot already has an account. Log in instead.');
            await db.set(pilot, { id });
          }
          await db.set(`save:${id}`, { rev: 1, at: now(), z, backup: pilotCopy(m.key, '', m.backup) });
        } catch (e) { await db.del(`acct:${id}`).catch(() => {}); throw e; }
        return { user, token, rev: 1, recovery: code };
      });
    },
    async login(m, ip) {
      const id = nameOf(m).toLowerCase(), pass = String(m.pass || '').slice(0, 128);
      limit(`login|${ip}`, 30, 9e5); limit(`user|${id}`, 12, 9e5);
      return alone(id, async () => {
        const a = await db.get(`acct:${id}`);
        if (!await matches(pass, a && a.pass)) throw new Refusal('wrong', 'Wrong username or password.', 403);
        hits.delete(`user|${id}`); const token = newSession(a); await db.set(`acct:${id}`, a);
        return { user: a.user, token, ...await handover(id, a) };
      });
    },
    async recover(m, ip) {   // forgotten password: the code from sign-up sets a new one and is replaced
      const id = nameOf(m).toLowerCase(), pass = passOf(m.pass);
      limit(`login|${ip}`, 30, 9e5); limit(`code|${id}`, 8, 36e5);
      return alone(id, async () => {
        const a = await db.get(`acct:${id}`);
        if (!await matches(plainCode(m.code).slice(0, 40), a && a.code)) throw new Refusal('wrong', 'Wrong username or recovery code.', 403);
        const code = recoveryCode(); a.pass = await seal(pass); a.code = await seal(plainCode(code)); a.sessions = []; const token = newSession(a); await db.set(`acct:${id}`, a);
        hits.delete(`user|${id}`); return { user: a.user, token, recovery: code, ...await handover(id, a) };
      });
    },
    async password(m, ip) {   // also logs out every other device
      const id = nameOf(m).toLowerCase(), pass = passOf(m.pass); limit(`login|${ip}`, 30, 9e5);
      return alone(id, async () => {
        const { a, s } = await signedIn(m); limit(`user|${id}`, 12, 9e5);
        if (!await matches(String(m.old || '').slice(0, 128), a.pass)) throw new Refusal('wrong', 'Your current password is wrong.', 403);
        hits.delete(`user|${id}`); a.pass = await seal(pass); a.sessions = [s]; await db.set(`acct:${id}`, a); return {};
      });
    },
    async pull(m) {
      const { id, a } = await signedIn(m), h = await handover(id, a);
      return h.rev === m.rev ? { rev: h.rev, same: true, backup: h.backup } : h;
    },
    async push(m) {   // rev is the save this device last had; a different one means another device saved in between
      const z = saveOf(m.save);
      return alone(nameOf(m).toLowerCase(), async () => {
        const { id, a } = await signedIn(m), v = await db.get(`save:${id}`), rev = v ? v.rev : 0;
        if (rev !== m.rev && m.force !== true) return { conflict: true, ...await handover(id, a) };
        const backup = pilotCopy(a.key, v && v.backup, m.backup); await db.set(`save:${id}`, { rev: rev + 1, at: now(), z, backup }); return { rev: rev + 1 };
      });
    },
    async logout(m) {
      return alone(nameOf(m).toLowerCase(), async () => { const { id, a, s } = await signedIn(m); a.sessions = a.sessions.filter(x => x !== s); await db.set(`acct:${id}`, a); return {}; });
    }
  };
  async function run(m, ip) {
    if (!db) throw new Refusal('accounts-off', 'Accounts are not switched on for this server yet.', 503);
    if (!m || typeof m !== 'object' || !Object.prototype.hasOwnProperty.call(OPS, m.op)) throw new Refusal('bad-request', 'Unknown request.');
    limit(`any|${ip}`, 90, 60000, 'Too many requests. Wait a minute.');
    return OPS[m.op](m, ip);
  }
  // Answers POST /account. "acct" tells the game it reached a server that knows about accounts.
  function handle(req, res, ip) {
    const answer = (status, body) => { if (res.writableEnded) return; res.writeHead(status, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' }); res.end(JSON.stringify({ acct: 1, ...body })); };
    const parts = []; let size = 0, dead = false;
    req.on('error', () => { dead = true; });
    req.on('data', d => { if (dead) return; size += d.length; if (size > BODY_MAX) { dead = true; answer(413, { code: 'too-big', msg: 'This save is too large to store.' }); setTimeout(() => req.destroy(), 500); } else parts.push(d); });
    req.on('end', async () => {
      if (dead) return;
      let m = null; try { m = JSON.parse(Buffer.concat(parts).toString('utf8')); } catch (e) { /* refused below */ }
      try { answer(200, { ok: true, ...await run(m, ip) }); }
      catch (e) {
        if (e instanceof Refusal) return answer(e.status, { code: e.code, msg: e.message });
        console.error('account error:', m && m.op, e.message); answer(500, { code: 'server', msg: 'The account server had a problem. Nothing was changed. Try again.' });
      }
    });
  }
  return { handle, describe: () => ({ on: !!db, storage: db ? db.kind : 'none', ...(why ? { error: why } : {}) }) };
}
module.exports = { create };
