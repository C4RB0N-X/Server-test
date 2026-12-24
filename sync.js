'use strict';
// Trusted devices: up to 8 devices that share one pilot (rank, clan, CV) and one save. The newest progress wins.
// Requests are plain HTTPS: POST /sync with a JSON body { op, ... }.
//
// There are no usernames or passwords. A device joins with a short code shown on a device that is already trusted;
// the code lasts 10 minutes and works once. Each device then holds its own secret, so it can be removed on its own.
//
// Shared saves must outlive a restart, and Render's free plan wipes the disk on every restart. So sync is only
// switched on when there is somewhere lasting to keep them:
//   UPSTASH_REDIS_REST_URL + UPSTASH_REDIS_REST_TOKEN   a free Upstash Redis database, or
//   DATA_DIR                                            a folder on a paid Render disk.
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');

const BODY_MAX = 700 * 1024, SAVE_MAX = 400 * 1024;
const DEVICES_MAX = 8, CODE_MS = 10 * 60000;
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
    set: async (k, v, ttl) => { await run('SET', `ce:${k}`, JSON.stringify(v), ...(ttl ? ['EX', String(ttl)] : [])); },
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
    del: async k => { try { await fsp.unlink(file(k)); } catch (e) { if (e.code !== 'ENOENT') throw e; } }
  };
}
function pickStore(env) {
  if (env.UPSTASH_REDIS_REST_URL && env.UPSTASH_REDIS_REST_TOKEN) return redisStore(env.UPSTASH_REDIS_REST_URL.trim().replace(/\/+$/, ''), env.UPSTASH_REDIS_REST_TOKEN.trim());
  if (env.DATA_DIR) return fileStore(path.join(env.DATA_DIR, 'sync'));
  if (env.RENDER || env.RENDER_SERVICE_ID) return null;
  return fileStore(path.join(__dirname, 'data', 'sync'));   // your own computer
}

const LETTERS = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
function newCode() { let s = ''; while (s.length < 8) { const b = crypto.randomBytes(1)[0]; if (b < 248) s += LETTERS[b % 31]; } return s; }
const plainCode = c => String(c || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 12);

// ---------------------------------------------------------------------------
// Limits, so nobody can guess codes or fill the database
// ---------------------------------------------------------------------------
const hits = new Map();
function limit(key, max, ms, msg) {
  const t = now(), h = hits.get(key);
  if (!h || t > h.until) { hits.set(key, { n: 1, until: t + ms }); return; }
  if (++h.n > max) throw new Refusal('slow-down', msg || `Too many tries. Wait ${Math.max(1, Math.ceil((h.until - t) / 60000))} min and try again.`, 429);
}
setInterval(() => { const t = now(); for (const [k, h] of hits) if (t > h.until) hits.delete(k); }, 60000).unref();
// One change at a time per group of devices.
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
  const hex = (v, what) => { if (typeof v !== 'string' || !/^[a-f0-9]{32,64}$/.test(v)) throw new Refusal('bad-request', `Missing ${what}. Reload the game and try again.`); return v; };
  const nameOf = n => String(n || '').replace(/[^\p{L}\p{N} ._'()\u00b7-]/gu, '').trim().slice(0, 24) || 'Device';
  const timeOf = t => (Number.isFinite(t) && t > 0 ? Math.min(Math.floor(t), now()) : 0);   // a fast clock cannot win every time
  const saveOf = s => {
    if (typeof s !== 'string' || !s) throw new Refusal('bad-save', 'That save could not be read.'); if (Buffer.byteLength(s) > SAVE_MAX) throw new Refusal('too-big', 'This save is too large to sync.', 413);
    let d; try { d = JSON.parse(s); } catch (e) { d = null; }
    if (!d || typeof d !== 'object' || Array.isArray(d) || !Object.keys(d).every(k => /^redliner-/.test(k) && typeof d[k] === 'string')) throw new Refusal('bad-save', 'That save could not be read.');
    return zlib.deflateRawSync(Buffer.from(s)).toString('base64');
  };
  const openSave = z => zlib.inflateRawSync(Buffer.from(z, 'base64'), { maxOutputLength: SAVE_MAX * 2 }).toString('utf8');
  // The freshest signed copy of this pilot's rank and clan: the running server's own, or the one kept with the save.
  function pilotCopy(key, kept, offered) {
    const pid = profileId(key), at = b => { const d = b && backupRead(b); return d && d.pid === pid ? d.at || 1 : 0; };
    const best = at(offered) > at(kept) ? offered : at(kept) ? kept : '';
    if (!store.data.profiles[pid] && best) restoreFromBackup(pid, backupRead(best));
    return store.data.profiles[pid] ? backupFor(store.data.profiles[pid]) : best;
  }
  const list = (g, me) => g.devices.map(d => ({ id: d.id, name: d.name, seen: d.seen, ...(d === me ? { me: true } : {}) }));
  async function trusted(m) {
    const gid = hex(m.gid, 'sync group'), h = sha(hex(m.token, 'device key')), g = await db.get(`group:${gid}`), me = g && g.devices.find(d => d.h === h);
    if (!me) throw new Refusal('removed', 'This device is no longer one of the trusted devices.', 401);
    return { gid, g, me };
  }
  async function shared(gid, g) {
    const v = await db.get(`gsave:${gid}`); if (!v) throw new Error('save missing');
    return { rev: v.rev, at: v.at, by: v.by, save: openSave(v.z), key: g.key, backup: pilotCopy(g.key, v.backup) };
  }
  const badCode = () => new Refusal('bad-code', 'That code is wrong, used or expired. Get a new one on your other device.', 404);
  async function byCode(code) {
    const k = `code:${sha(plainCode(code))}`, c = await db.get(k), g = c && now() < c.exp ? await db.get(`group:${c.gid}`) : null;
    if (!g) throw badCode();
    return { k, c, g };
  }
  const device = (m, token) => ({ id: crypto.randomBytes(6).toString('hex'), name: nameOf(m.name), h: sha(token), seen: now() });

  const OPS = {
    async create(m, ip) {   // the first trusted device. The game picks gid and token, so a repeated request is harmless
      const gid = hex(m.gid, 'sync group'), token = hex(m.token, 'device key'), key = hex(m.key, 'pilot'), z = saveOf(m.save);
      return alone(gid, async () => {
        if (await db.get(`group:${gid}`)) { const { g, me } = await trusted(m), v = await db.get(`gsave:${gid}`); return { rev: v.rev, at: v.at, devices: list(g, me) }; }
        limit(`new|${ip}`, 15, 36e5, 'Too many new sync groups from this connection. Try again in an hour.');
        const me = device(m, token), g = { key, created: now(), devices: [me] }, at = timeOf(m.at);
        await db.set(`gsave:${gid}`, { rev: 1, at, by: me.name, z, backup: pilotCopy(key, '', m.backup) });
        await db.set(`group:${gid}`, g); return { rev: 1, at, devices: list(g, me) };
      });
    },
    async code(m, ip) {
      limit(`code|${ip}`, 30, 36e5);
      return alone(hex(m.gid, 'sync group'), async () => {
        const { gid, g } = await trusted(m); if (g.devices.length >= DEVICES_MAX) throw new Refusal('full', `You already have ${DEVICES_MAX} trusted devices. Remove one first.`);
        const code = newCode(), exp = now() + CODE_MS, k = `code:${sha(code)}`;
        await db.set(k, { gid, exp }, CODE_MS / 1000); if (g.code) await db.del(g.code); g.code = k; await db.set(`group:${gid}`, g);
        return { code: `${code.slice(0, 4)}-${code.slice(4)}`, exp };
      });
    },
    async look(m, ip) {   // what is behind a code, so the player can see which save will win before linking
      limit(`try|${ip}`, 15, 6e5); const { c, g } = await byCode(m.code); if (c.by) throw badCode();
      const d = await shared(c.gid, g); return { rev: d.rev, at: d.at, by: d.by, save: d.save, devices: g.devices.map(x => ({ name: x.name })) };
    },
    async join(m, ip) {
      limit(`join|${ip}`, 15, 6e5); const token = hex(m.token, 'device key'), first = await byCode(m.code);
      return alone(first.c.gid, async () => {
        const { k, c, g } = await byCode(m.code), h = sha(token); let me = g.devices.find(d => d.h === h);
        if (c.by && c.by !== h) throw badCode();
        if (!me) {
          if (g.devices.length >= DEVICES_MAX) throw new Refusal('full', `There are already ${DEVICES_MAX} trusted devices. Remove one first.`);
          me = device(m, token); g.devices.push(me); await db.set(k, { ...c, by: h }, CODE_MS / 1000); await db.set(`group:${c.gid}`, g);
        }
        return { gid: c.gid, devices: list(g, me), ...await shared(c.gid, g) };
      });
    },
    async pull(m) {
      return alone(hex(m.gid, 'sync group'), async () => {
        const { gid, g, me } = await trusted(m); if (now() - me.seen > 6e5) { me.seen = now(); await db.set(`group:${gid}`, g); }
        const d = await shared(gid, g), devices = list(g, me);
        return d.rev === m.rev ? { rev: d.rev, at: d.at, same: true, backup: d.backup, devices } : { ...d, devices };
      });
    },
    // rev is the save this device last had. If another device has saved since, the newer progress wins, and the
    // one that loses is handed back so the game can offer to restore it.
    async push(m) {
      const z = saveOf(m.save), at = timeOf(m.at);
      return alone(hex(m.gid, 'sync group'), async () => {
        const { gid, g, me } = await trusted(m), v = await db.get(`gsave:${gid}`); if (!v) throw new Error('save missing');
        const same = v.rev === m.rev; if (!same && at <= v.at) return { newer: true, ...await shared(gid, g) };
        const next = { rev: v.rev + 1, at: same ? Math.max(at, v.at) : at, by: me.name, z, backup: pilotCopy(g.key, v.backup, m.backup) };
        await db.set(`gsave:${gid}`, next);
        return { rev: next.rev, at: next.at, ...(same ? {} : { over: { save: openSave(v.z), at: v.at, by: v.by } }) };
      });
    },
    async rename(m) {
      return alone(hex(m.gid, 'sync group'), async () => { const { gid, g, me } = await trusted(m); me.name = nameOf(m.name); await db.set(`group:${gid}`, g); return { devices: list(g, me) }; });
    },
    async remove(m) {   // with your own id: leave
      return alone(hex(m.gid, 'sync group'), async () => {
        const { gid, g, me } = await trusted(m); g.devices = g.devices.filter(d => d.id !== m.id); if (g.code) { await db.del(g.code); g.code = ''; }
        if (!g.devices.length) { await db.del(`group:${gid}`); await db.del(`gsave:${gid}`); return { devices: [] }; }
        await db.set(`group:${gid}`, g); return { devices: list(g, me) };
      });
    }
  };
  async function run(m, ip) {
    if (!db) throw new Refusal('sync-off', 'Device sync is not switched on for this server yet.', 503);
    if (!m || typeof m !== 'object' || !Object.prototype.hasOwnProperty.call(OPS, m.op)) throw new Refusal('bad-request', 'Unknown request.');
    limit(`any|${ip}`, 90, 60000, 'Too many requests. Wait a minute.');
    return OPS[m.op](m, ip);
  }
  // Answers POST /sync. "sync" tells the game it reached a server that can do this; "now" lets it allow for a wrong clock.
  function handle(req, res, ip) {
    const answer = (status, body) => { if (res.writableEnded) return; res.writeHead(status, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' }); res.end(JSON.stringify({ sync: 1, now: now(), ...body })); };
    const parts = []; let size = 0, dead = false;
    req.on('error', () => { dead = true; });
    req.on('data', d => { if (dead) return; size += d.length; if (size > BODY_MAX) { dead = true; answer(413, { code: 'too-big', msg: 'This save is too large to sync.' }); setTimeout(() => req.destroy(), 500); } else parts.push(d); });
    req.on('end', async () => {
      if (dead) return;
      let m = null; try { m = JSON.parse(Buffer.concat(parts).toString('utf8')); } catch (e) { /* refused below */ }
      try { answer(200, { ok: true, ...await run(m, ip) }); }
      catch (e) {
        if (e instanceof Refusal) return answer(e.status, { code: e.code, msg: e.message });
        console.error('sync error:', m && m.op, e.message); answer(500, { code: 'server', msg: 'The sync server had a problem. Nothing was changed. Try again.' });
      }
    });
  }
  return { handle, describe: () => ({ on: !!db, storage: db ? db.kind : 'none', ...(why ? { error: why } : {}) }) };
}
module.exports = { create };
