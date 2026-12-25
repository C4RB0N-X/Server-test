'use strict';
// Player accounts: a username and password that carry one pilot (rank, clan, CV) and one save between devices.
// Requests travel over the same WebSocket address the game plays on, so where Online works, logging in works.
//
//   game -> server   { t:'acct', id, i, n, d }    piece i of n of a JSON request { op, ... }; long saves need several
//   server -> game   { t:'acct', id, got:1 }      the whole request has arrived
//                    { t:'acct', id, r }          the answer: { ok:true, ... } or { code, msg }
//
// The game picks its own session token, so a request that is repeated because the connection dropped is harmless.
// When two devices have both made progress, the newer progress wins and the other is handed back to be restored.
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

const PIECES_MAX = 60, BODY_MAX = 1200000, SAVE_MAX = 400 * 1024;
const SESSIONS_MAX = 10, SESSION_MS = 180 * 864e5;
const now = () => Date.now();
const sha = t => crypto.createHash('sha256').update(t).digest('hex');
class Refusal extends Error { constructor(code, msg) { super(msg); this.code = code; } }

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
  if (env.UPSTASH_REDIS_REST_URL && env.UPSTASH_REDIS_REST_TOKEN) return redisStore(env.UPSTASH_REDIS_REST_URL.trim().replace(/\/+$/, ''), env.UPSTASH_REDIS_REST_TOKEN.trim());
  if (env.DATA_DIR) return fileStore(path.join(env.DATA_DIR, 'accounts'));
  if (env.RENDER || env.RENDER_SERVICE_ID) return null;
  return fileStore(path.join(__dirname, 'data', 'accounts'));   // your own computer
}

// ---------------------------------------------------------------------------
// Passwords. scrypt is slow on purpose; two at a time keeps matches smooth.
// ---------------------------------------------------------------------------
let hashing = 0; const hashQueue = [];
async function scrypt(secret, salt) {
  if (hashing >= 2) { if (hashQueue.length > 40) throw new Refusal('busy', 'The server is busy. Try again in a moment.'); await new Promise(r => hashQueue.push(r)); }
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
  if (++h.n > max) throw new Refusal('slow-down', msg || `Too many tries. Wait ${Math.max(1, Math.ceil((h.until - t) / 60000))} min and try again.`);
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
  const pack = require('./supporter').create({ db, alone, limit, Refusal, env, supporters: core.supporters, profileId });
  const friends = require('./friends').create({ db, alone, limit, Refusal, core, profileId, now });
  const nameOf = m => { const u = String(m.user || '').trim(); if (!/^[A-Za-z0-9_-]{3,16}$/.test(u)) throw new Refusal('bad-user', 'Usernames are 3–16 letters, numbers, _ or -.'); return u; };
  const passOf = p => { if (typeof p !== 'string' || p.length < 8 || p.length > 128) throw new Refusal('bad-pass', 'Passwords need 8–128 characters.'); return p; };
  const saveOf = s => {
    if (typeof s !== 'string' || !s) throw new Refusal('bad-save', 'That save could not be read.'); if (Buffer.byteLength(s) > SAVE_MAX) throw new Refusal('too-big', 'This save is too large to store.');
    let d; try { d = JSON.parse(s); } catch (e) { d = null; }
    if (!d || typeof d !== 'object' || Array.isArray(d) || !Object.keys(d).every(k => /^redliner-/.test(k) && typeof d[k] === 'string')) throw new Refusal('bad-save', 'That save could not be read.');
    return zlib.deflateRawSync(Buffer.from(s)).toString('base64');
  };
  const timeOf = v => (Number.isFinite(v) && v > 0 ? Math.min(Math.floor(v), now()) : 0);   // a fast clock cannot win every time
  const openSave = z => zlib.inflateRawSync(Buffer.from(z, 'base64'), { maxOutputLength: SAVE_MAX * 2 }).toString('utf8');
  // The freshest signed copy of this pilot's rank and clan: the running server's own, or the one kept with the account.
  function pilotCopy(key, kept, offered) {
    const pid = profileId(key), at = b => { const d = b && backupRead(b); return d && d.pid === pid ? d.at || 1 : 0; };
    const best = at(offered) > at(kept) ? offered : at(kept) ? kept : '';
    if (!store.data.profiles[pid] && best) restoreFromBackup(pid, backupRead(best));
    return store.data.profiles[pid] ? backupFor(store.data.profiles[pid]) : best;
  }
  const tokenOf = m => { if (typeof m.token !== 'string' || !/^[a-f0-9]{64}$/.test(m.token)) throw new Refusal('bad-request', 'Reload the game and try again.'); return m.token; };
  const hasSession = (a, token) => !!a && a.sessions.some(s => s.h === sha(token));
  function addSession(a, token) {
    const t = now(), h = sha(token);
    a.sessions = a.sessions.filter(s => s.h !== h && t - s.at < SESSION_MS).sort((x, y) => y.at - x.at).slice(0, SESSIONS_MAX - 1); a.sessions.push({ h, at: t });
  }
  async function signedIn(m) {
    const id = nameOf(m).toLowerCase(), a = await db.get(`acct:${id}`), h = typeof m.token === 'string' ? sha(m.token) : '', s = a && a.sessions.find(x => x.h === h);
    if (!s || now() - s.at > SESSION_MS) throw new Refusal('signed-out', 'You have been logged out on this device. Log in again.');
    if (now() - s.at > 864e5) { s.at = now(); await db.set(`acct:${id}`, a); }
    return { id, a, s };
  }
  // What a device needs to become this pilot.
  async function handover(id, a) { const v = await db.get(`save:${id}`); return { rev: v ? v.rev : 0, at: v ? v.at : 0, save: v ? openSave(v.z) : '', key: a.key, backup: pilotCopy(a.key, v && v.backup), items: await pack.itemsOf(id, a.key) }; }

  const OPS = {
    async signup(m, ip) {
      const user = nameOf(m), id = user.toLowerCase(), pass = passOf(m.pass), z = saveOf(m.save), token = tokenOf(m), at = timeOf(m.at);
      if (typeof m.key !== 'string' || !/^[a-f0-9]{32,64}$/.test(m.key)) throw new Refusal('bad-key', 'This device has no pilot yet. Reload the game and try again.');
      limit(`new|${ip}`, 15, 36e5, 'Too many new accounts from this connection. Try again in an hour.');
      return alone(id, async () => {
        const code = recoveryCode(), was = await db.get(`acct:${id}`);
        if (was) {   // taken, unless this is the same sign-up again because its answer got lost
          if (!hasSession(was, token) || !await matches(pass, was.pass)) throw new Refusal('taken', 'That username is taken.');
          const v = await db.get(`save:${id}`); if (v) { was.code = await seal(plainCode(code)); await db.set(`acct:${id}`, was); return { user: was.user, rev: v.rev, at: v.at, recovery: code }; }
          await db.del(`acct:${id}`);
        }
        const a = { user, created: now(), key: m.key, pass: await seal(pass), code: await seal(plainCode(code)), sessions: [] }, pilot = `pilot:${profileId(m.key)}`; addSession(a, token);
        if (!await db.add(`acct:${id}`, a)) throw new Refusal('taken', 'That username is taken.');
        try {
          if (!await db.add(pilot, { id })) {
            const owner = await db.get(pilot); if (owner && owner.id !== id && await db.get(`acct:${owner.id}`)) throw new Refusal('has-account', 'This pilot already has an account. Log in instead.');
            await db.set(pilot, { id });
          }
          await db.set(`save:${id}`, { rev: 1, at, z, backup: pilotCopy(m.key, '', m.backup) });
        } catch (e) { await db.del(`acct:${id}`).catch(() => {}); throw e; }
        return { user, rev: 1, at, recovery: code, items: await pack.itemsOf(id, a.key) };
      });
    },
    async login(m, ip) {
      const id = nameOf(m).toLowerCase(), pass = String(m.pass || '').slice(0, 128), token = tokenOf(m);
      limit(`login|${ip}`, 30, 9e5); limit(`user|${id}`, 12, 9e5);
      return alone(id, async () => {
        const a = await db.get(`acct:${id}`);
        if (!await matches(pass, a && a.pass)) throw new Refusal('wrong', 'Wrong username or password.');
        hits.delete(`user|${id}`); addSession(a, token); await db.set(`acct:${id}`, a);
        return { user: a.user, ...await handover(id, a) };
      });
    },
    async recover(m, ip) {   // forgotten password: the code from sign-up sets a new one and is replaced
      const id = nameOf(m).toLowerCase(), pass = passOf(m.pass), token = tokenOf(m);
      limit(`login|${ip}`, 30, 9e5); limit(`code|${id}`, 8, 36e5);
      return alone(id, async () => {
        const a = await db.get(`acct:${id}`), again = hasSession(a, token) && await matches(pass, a.pass);   // the same request, its answer got lost
        if (!again && !await matches(plainCode(m.code).slice(0, 40), a && a.code)) throw new Refusal('wrong', 'Wrong username or recovery code.');
        const code = recoveryCode(); a.pass = await seal(pass); a.code = await seal(plainCode(code)); a.sessions = []; addSession(a, token); await db.set(`acct:${id}`, a);
        hits.delete(`user|${id}`); return { user: a.user, recovery: code, ...await handover(id, a) };
      });
    },
    async password(m, ip) {   // also logs out every other device
      const id = nameOf(m).toLowerCase(), pass = passOf(m.pass); limit(`login|${ip}`, 30, 9e5);
      return alone(id, async () => {
        const { a, s } = await signedIn(m); limit(`user|${id}`, 12, 9e5);
        if (!await matches(String(m.old || '').slice(0, 128), a.pass) && !(a.sessions.length === 1 && await matches(pass, a.pass))) throw new Refusal('wrong', 'Your current password is wrong.');
        hits.delete(`user|${id}`); a.pass = await seal(pass); a.sessions = [s]; await db.set(`acct:${id}`, a); return {};
      });
    },
    async pull(m) {
      const { id, a } = await signedIn(m), h = await handover(id, a);
      return h.rev === m.rev ? { rev: h.rev, at: h.at, same: true, backup: h.backup, items: h.items } : h;
    },
    // rev is the save this device last had. If another device has saved since, the newer progress wins, and the
    // one that loses is handed back so the game can offer to restore it.
    async push(m) {
      const z = saveOf(m.save), at = timeOf(m.at);
      return alone(nameOf(m).toLowerCase(), async () => {
        const { id, a } = await signedIn(m), v = await db.get(`save:${id}`), rev = v ? v.rev : 0, same = rev === m.rev;
        if (v && !same) { if (v.z === z) return { rev, at: v.at }; if (at < v.at) return { newer: true }; }   // the first: this very save arrived before, its answer got lost
        const next = { rev: rev + 1, at: same && v ? Math.max(at, v.at) : at, z, backup: pilotCopy(a.key, v && v.backup, m.backup) };
        await db.set(`save:${id}`, next); return { rev: next.rev, at: next.at, ...(same || !v ? {} : { over: { save: openSave(v.z), at: v.at } }) };
      });
    },
    async friends(m) { const { id, a } = await signedIn(m); return friends(id, a, m); },
    async shop() { return pack.info(); },
    async claim(m, ip) { const { id, a } = await signedIn(m); return { items: await pack.claim(id, a.key, m.what, ip) }; },
    async logout(m) {
      return alone(nameOf(m).toLowerCase(), async () => { const { id, a, s } = await signedIn(m); a.sessions = a.sessions.filter(x => x !== s); await db.set(`acct:${id}`, a); return {}; });
    }
  };
  async function run(m, ip) {
    if (!db) throw new Refusal('accounts-off', 'Accounts are not switched on for this server yet.');
    if (!m || typeof m !== 'object' || !Object.prototype.hasOwnProperty.call(OPS, m.op)) throw new Refusal('bad-request', 'Unknown request.');
    limit(`any|${ip}`, 90, 60000, 'Too many requests. Wait a minute.');
    return OPS[m.op](m, ip);
  }
  // One piece of a request. A connection sends one request at a time; "now" lets the game allow for a wrong clock.
  async function message(conn, m) {
    const { id, i, n, d } = m, say = x => conn.send({ t: 'acct', id, ...x });
    if (!Number.isInteger(id) || !Number.isInteger(n) || n < 1 || n > PIECES_MAX || !Number.isInteger(i) || typeof d !== 'string') { conn.acct = null; return say({ r: { code: 'too-big', msg: 'This save is too large to store.' } }); }
    if (i === 0) conn.acct = { id, n, text: '', next: 0 };
    const p = conn.acct; if (!p || p.id !== id || p.n !== n || p.next !== i) { conn.acct = null; return; }
    p.text += d; p.next++; if (p.text.length > BODY_MAX) { conn.acct = null; return say({ r: { code: 'too-big', msg: 'This save is too large to store.' } }); }
    if (p.next < n) return;
    conn.acct = null; say({ got: 1 });
    let q = null; try { q = JSON.parse(p.text); } catch (e) { /* refused below */ }
    try { say({ r: { ok: true, ...await run(q, conn.ip), now: now() } }); }
    catch (e) {
      if (e instanceof Refusal) return say({ r: { code: e.code, msg: e.message, now: now() } });
      console.error('account error:', q && q.op, e.message); say({ r: { code: 'server', msg: 'The account server had a problem. Nothing was changed. Try again.' } });
    }
  }
  return { message, kofi: pack.handle, shop: pack.describe, describe: () => ({ on: !!db, storage: db ? db.kind : 'none', ...(why ? { error: why } : {}) }) };
}
module.exports = { create };
