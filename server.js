'use strict';
// REDLINER multiplayer server.
// Zero dependencies: the WebSocket protocol (RFC 6455) is implemented on Node's
// built-in http/crypto modules, so `node server.js` is all Render needs.
//
// The server owns everything that decides a match: rooms, who is in them, the
// match clock, health, damage, kills, scores, respawn positions and the result.
// Clients send their movement and their hit claims; the server checks every
// claim (alive, in range, damage cap, damage-per-second budget, spawn
// protection) before anything happens, and rejects movement that is too fast.

const http = require('http');
const crypto = require('crypto');

const VERSION = '1.0.0';
const PORT = Number(process.env.PORT) || 8787;
const MAX_PLAYERS = 4;
const MIN_PLAYERS = 2;
const RECONNECT_GRACE_MS = Number(process.env.RECONNECT_GRACE_MS) || 30000;
const TICK_MS = 50;                      // 20 Hz snapshots
const RESPAWN_MS = 3000;
const SPAWN_PROTECT_MS = 1500;
const COUNTDOWN_MS = Number(process.env.COUNTDOWN_MS) || 4000;
const RESULTS_MS = Number(process.env.RESULTS_MS) || 9000;
const PUBLIC_AUTOSTART_MS = 5000;
const IDLE_TIMEOUT_MS = 25000;
const MAX_FRAME = 64 * 1024;
const MAPS = ['tokyo', 'neon', 'ruins', 'harbor', 'forest'];
const KILL_TARGETS = [10, 15, 25];
const TIME_LIMITS = [180, 300, 480];
const VOID_Y = -80;
const MAX_SPEED = 260;                   // units/s; the game's fastest legit movement stays well under this
// Same spawn points the game uses for every non-disaster map.
const SPAWNS = [[-55, 4, -55], [55, 4, -55], [0, 12, 0], [-68, 13, 0], [68, 13, 0], [0, 4, -75], [0, 14, 62]];
// Per-weapon limits. `max` = largest single hit the game can deal with it; `range` includes lag slack.
const WEAPONS = {
  ace:      { max: 100, range: 290 },
  phoenix:  { max: 68,  range: 230 },
  siege:    { max: 18,  range: 100 },
  revolt:   { max: 19,  range: 210 },
  monarch:  { max: 145, range: 350 },
  redliner: { max: 45,  range: 26 },
  melee:    { max: 65,  range: 32 }
};
const DPS_BUCKET = 320;                  // burst capacity (damage)
const DPS_REFILL = 240;                  // damage per second refill
const ID_RE = /^[a-z0-9-]{1,48}$/;

// ---------------------------------------------------------------------------
// Minimal WebSocket implementation
// ---------------------------------------------------------------------------
class Conn {
  constructor(socket) {
    this.socket = socket;
    this.buf = Buffer.alloc(0);
    this.frags = [];
    this.open = true;
    this.lastSeen = Date.now();
    this.onmessage = null;
    this.onclose = null;
    this.rate = { t: Date.now(), n: 0 };
    socket.setNoDelay(true);
    socket.on('data', d => this.onData(d));
    socket.on('close', () => this.closed());
    socket.on('error', () => this.closed());
  }
  onData(d) {
    this.lastSeen = Date.now();
    this.buf = this.buf.length ? Buffer.concat([this.buf, d]) : d;
    while (this.open) {
      const b = this.buf;
      if (b.length < 2) return;
      const fin = (b[0] & 0x80) !== 0, op = b[0] & 0x0f, masked = (b[1] & 0x80) !== 0;
      let len = b[1] & 0x7f, off = 2;
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (b.length < 10) return; const hi = b.readUInt32BE(2); len = b.readUInt32BE(6); if (hi) return this.kill(1009); off = 10; }
      if (len > MAX_FRAME) return this.kill(1009);
      if (!masked) return this.kill(1002);       // clients must mask
      if (b.length < off + 4 + len) return;
      const mask = b.subarray(off, off + 4); off += 4;
      const payload = Buffer.from(b.subarray(off, off + len));
      for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i & 3];
      this.buf = b.subarray(off + len);
      if (op === 0x8) { this.sendFrame(0x8, payload.subarray(0, 2)); return this.kill(); }
      if (op === 0x9) { this.sendFrame(0xA, payload); continue; }
      if (op === 0xA) continue;
      if (op === 0x1 || op === 0x0 || op === 0x2) {
        this.frags.push(payload);
        const total = this.frags.reduce((n, f) => n + f.length, 0);
        if (total > MAX_FRAME) return this.kill(1009);
        if (!fin) continue;
        const msg = Buffer.concat(this.frags).toString('utf8');
        this.frags = [];
        if (op === 0x2) continue;                 // binary not used
        // Flood guard: at most 90 messages per second per socket.
        const now = Date.now();
        if (now - this.rate.t > 1000) { this.rate.t = now; this.rate.n = 0; }
        if (++this.rate.n > 90) continue;
        let data;
        try { data = JSON.parse(msg); } catch (e) { continue; }
        if (data && typeof data === 'object' && this.onmessage) {
          try { this.onmessage(data); } catch (e) { console.error('handler error', e); }
        }
        continue;
      }
      return this.kill(1002);
    }
  }
  sendFrame(op, payload) {
    if (!this.open || this.socket.destroyed) return;
    const len = payload.length;
    let head;
    if (len < 126) { head = Buffer.from([0x80 | op, len]); }
    else if (len < 65536) { head = Buffer.alloc(4); head[0] = 0x80 | op; head[1] = 126; head.writeUInt16BE(len, 2); }
    else { head = Buffer.alloc(10); head[0] = 0x80 | op; head[1] = 127; head.writeUInt32BE(0, 2); head.writeUInt32BE(len, 6); }
    this.socket.write(Buffer.concat([head, payload]));
  }
  send(obj, droppable = false) {
    if (!this.open) return;
    // Under backpressure, skip snapshots (the next one supersedes them) but never events.
    if (droppable && this.socket.writableLength > 512 * 1024) return;
    this.sendFrame(0x1, Buffer.from(JSON.stringify(obj)));
  }
  ping() { this.sendFrame(0x9, Buffer.alloc(0)); }
  kill(code) {
    if (this.open && code) { const p = Buffer.alloc(2); p.writeUInt16BE(code, 0); this.sendFrame(0x8, p); }
    this.socket.end();
    this.socket.destroy();
    this.closed();
  }
  closed() {
    if (!this.open) return;
    this.open = false;
    if (this.onclose) this.onclose();
  }
}

// ---------------------------------------------------------------------------
// State
// ---------------------------------------------------------------------------
const players = new Map();   // id -> player
const tokens = new Map();    // resume token -> player id
const rooms = new Map();     // code -> room
let serial = 0;

const now = () => Date.now();
const rid = n => crypto.randomBytes(n).toString('hex');
const CODE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
function newCode() {
  for (;;) {
    let c = '';
    const bytes = crypto.randomBytes(5);
    for (let i = 0; i < 5; i++) c += CODE_ALPHABET[bytes[i] % CODE_ALPHABET.length];
    if (!rooms.has(c)) return c;
  }
}
function cleanName(raw) {
  const s = String(raw || '').replace(/[^A-Za-z0-9 _\-]/g, '').replace(/\s+/g, ' ').trim().slice(0, 16);
  return s.length >= 2 ? s : `PILOT-${String(1000 + Math.floor(Math.random() * 9000))}`;
}
function cleanId(v, fallback) { return typeof v === 'string' && ID_RE.test(v) ? v : fallback; }
function finite(v) { return typeof v === 'number' && Number.isFinite(v); }
function vec(a) { return Array.isArray(a) && a.length === 3 && a.every(finite) && a.every(x => Math.abs(x) < 5000) ? a : null; }
function dist(a, b) { return Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]); }

function makePlayer(conn, name) {
  const p = {
    id: `p${++serial}`, token: rid(16), name: cleanName(name), conn, connected: true, dcAt: 0,
    room: null, ready: false,
    loadout: { gun: 'ace', gunSkin: '', swordSkin: '', vfx: 'default' },
    // match state
    pos: [0, 14, 62], vel: [0, 0, 0], yaw: 0, pitch: 0, flags: 0, atk: 0, lastState: 0,
    hp: 100, alive: true, score: 0, deaths: 0, respawnAt: 0, protectUntil: 0, teleportUntil: 0,
    bucket: DPS_BUCKET, bucketAt: now(), lastHitBy: null, lastHitAt: 0, rejected: 0, fxBudget: { t: 0, n: 0 }
  };
  players.set(p.id, p);
  tokens.set(p.token, p.id);
  return p;
}
function publicPlayer(p, room) {
  return { id: p.id, name: p.name, ready: p.ready, connected: p.connected, host: room.host === p.id, score: p.score, deaths: p.deaths, loadout: p.loadout };
}
function roomState(room) {
  return {
    t: 'room', code: room.code, public: room.public, host: room.host, phase: room.phase, max: MAX_PLAYERS, min: MIN_PLAYERS,
    settings: room.settings, players: room.order.map(id => players.get(id)).filter(Boolean).map(p => publicPlayer(p, room)),
    startsAt: room.startsAt || 0, endsAt: room.endsAt || 0, autoStartAt: room.autoStartAt || 0, serverNow: now()
  };
}
function broadcast(room, msg, except = null, droppable = false) {
  for (const id of room.order) {
    const p = players.get(id);
    if (p && p.connected && p.id !== except) p.conn.send(msg, droppable);
  }
}
function sendRoom(room) { broadcast(room, roomState(room)); }
function notice(room, msg, kind = 'info', except = null) { broadcast(room, { t: 'notice', msg, kind }, except); }

function createRoom(isPublic) {
  const room = {
    code: newCode(), public: isPublic, host: null, phase: 'lobby', order: [],
    settings: { map: 'tokyo', killTarget: 15, timeLimit: 300 },
    startsAt: 0, endsAt: 0, resultsUntil: 0, autoStartAt: 0, created: now(), emptySince: 0
  };
  rooms.set(room.code, room);
  return room;
}
function joinRoom(p, room) {
  if (p.room) leaveRoom(p, 'switched');
  if (room.order.length >= MAX_PLAYERS) return { ok: false, code: 'full', msg: `Room ${room.code} is full (${MAX_PLAYERS}/${MAX_PLAYERS}).` };
  if (room.phase !== 'lobby') return { ok: false, code: 'in-progress', msg: 'That match is already in progress. Try again when it returns to the lobby.' };
  // Unique names inside a room.
  const taken = new Set(room.order.map(id => players.get(id)).filter(Boolean).map(o => o.name.toLowerCase()));
  if (taken.has(p.name.toLowerCase())) { let i = 2; const base = p.name.slice(0, 13); while (taken.has(`${base} ${i}`.toLowerCase())) i++; p.name = `${base} ${i}`; }
  room.order.push(p.id);
  p.room = room.code; p.ready = false; p.score = 0; p.deaths = 0;
  if (!room.host) room.host = p.id;
  room.emptySince = 0; room.autoStartAt = 0;
  notice(room, `${p.name} joined the lobby`, 'join', p.id);
  sendRoom(room);
  return { ok: true };
}
function leaveRoom(p, reason = 'left') {
  const room = rooms.get(p.room);
  p.room = null; p.ready = false;
  if (!room) return;
  room.order = room.order.filter(id => id !== p.id);
  room.autoStartAt = 0;
  if (room.host === p.id) migrateHost(room);
  if (room.order.length === 0) { rooms.delete(room.code); return; }
  notice(room, reason === 'timeout' ? `${p.name} lost connection and was removed` : `${p.name} left`, 'leave');
  if (room.phase === 'playing' || room.phase === 'countdown') {
    broadcast(room, { t: 'gone', id: p.id });
    if (activeCount(room) < MIN_PLAYERS) endMatch(room, 'not-enough-players');
  } else if (room.phase === 'lobby') {
    // Lobby changes: everyone re-confirms.
  }
  sendRoom(room);
}
function migrateHost(room) {
  const next = room.order.map(id => players.get(id)).find(o => o && o.connected && o.id !== room.host)
    || room.order.map(id => players.get(id)).find(o => o && o.id !== room.host);
  const old = players.get(room.host);
  room.host = next ? next.id : null;
  if (next) { next.ready = false; notice(room, `${next.name} is now the host${old ? ` (${old.name} ${old.connected ? 'left' : 'disconnected'})` : ''}`, 'host'); }
}
function activeCount(room) { return room.order.map(id => players.get(id)).filter(p => p && (p.connected || now() - p.dcAt < RECONNECT_GRACE_MS)).length; }

// ---------------------------------------------------------------------------
// Match flow
// ---------------------------------------------------------------------------
function canStart(room) {
  const ps = room.order.map(id => players.get(id)).filter(Boolean);
  if (room.phase !== 'lobby') return 'Match already running.';
  if (ps.filter(p => p.connected).length < MIN_PLAYERS) return `Need at least ${MIN_PLAYERS} connected players.`;
  const notReady = ps.filter(p => p.id !== room.host && (!p.ready || !p.connected));
  if (notReady.length) return `Waiting for ${notReady.map(p => p.name).join(', ')} to ready up.`;
  return null;
}
function startCountdown(room) {
  room.phase = 'countdown';
  room.autoStartAt = 0;
  room.startsAt = now() + COUNTDOWN_MS;
  room.endsAt = room.startsAt + room.settings.timeLimit * 1000;
  const ps = room.order.map(id => players.get(id)).filter(Boolean);
  const order = SPAWNS.map((s, i) => i).sort(() => Math.random() - 0.5);
  ps.forEach((p, i) => {
    p.score = 0; p.deaths = 0; p.hp = 100; p.alive = true; p.respawnAt = 0;
    p.pos = SPAWNS[order[i % order.length]].slice(); p.vel = [0, 0, 0];
    p.protectUntil = room.startsAt + SPAWN_PROTECT_MS; p.teleportUntil = room.startsAt + 1500;
    p.bucket = DPS_BUCKET; p.lastHitBy = null; p.rejected = 0;
  });
  broadcast(room, {
    t: 'match', phase: 'countdown', map: room.settings.map, killTarget: room.settings.killTarget, timeLimit: room.settings.timeLimit,
    startsAt: room.startsAt, endsAt: room.endsAt, serverNow: now(),
    spawns: Object.fromEntries(ps.map(p => [p.id, p.pos])),
    players: ps.map(p => publicPlayer(p, room))
  });
  sendRoom(room);
}
function endMatch(room, reason) {
  if (room.phase !== 'playing' && room.phase !== 'countdown') return;
  room.phase = 'results';
  room.resultsUntil = now() + RESULTS_MS;
  const ps = room.order.map(id => players.get(id)).filter(Boolean);
  const standings = ps.map(p => ({ id: p.id, name: p.name, score: p.score, deaths: p.deaths, connected: p.connected }))
    .sort((a, b) => b.score - a.score || a.deaths - b.deaths);
  const tie = standings.length > 1 && standings[0].score === standings[1].score && standings[0].deaths === standings[1].deaths;
  broadcast(room, { t: 'end', reason, standings, winner: tie ? null : standings[0] && standings[0].id, until: room.resultsUntil, serverNow: now() });
  sendRoom(room);
}
function backToLobby(room) {
  room.phase = 'lobby';
  room.startsAt = room.endsAt = 0;
  room.order.map(id => players.get(id)).filter(Boolean).forEach(p => { p.ready = false; });
  sendRoom(room);
}
function spawnFor(room, p) {
  // Farthest spawn from living opponents.
  const foes = room.order.map(id => players.get(id)).filter(o => o && o !== p && o.alive);
  let best = SPAWNS[0], bestD = -1;
  for (const s of SPAWNS) {
    const d = foes.length ? Math.min(...foes.map(o => dist(o.pos, s))) : Math.random() * 100;
    if (d > bestD) { bestD = d; best = s; }
  }
  return best.slice();
}
function kill(room, victim, killer, weapon) {
  victim.alive = false; victim.hp = 0; victim.deaths++; victim.respawnAt = now() + RESPAWN_MS;
  if (killer && killer !== victim) {
    killer.score++;
    killer.hp = Math.min(100, killer.hp + 20);   // same +20 heal the game gives on a kill
  }
  broadcast(room, {
    t: 'kill', killer: killer && killer !== victim ? killer.id : null, victim: victim.id, w: weapon,
    vfx: killer && killer !== victim ? killer.loadout.vfx : 'default', pos: victim.pos, killerHp: killer ? killer.hp : 0, respawnAt: victim.respawnAt
  });
  if (killer && killer !== victim && killer.score >= room.settings.killTarget) endMatch(room, 'kill-target');
}
function refill(p) {
  const t = now();
  p.bucket = Math.min(DPS_BUCKET, p.bucket + (t - p.bucketAt) / 1000 * DPS_REFILL);
  p.bucketAt = t;
}

// ---------------------------------------------------------------------------
// Message handling
// ---------------------------------------------------------------------------
function handle(conn, state, m) {
  if (m.t === 'ping') { conn.send({ t: 'pong', c: m.c, s: now() }); return; }
  if (m.t === 'hello') {
    if (state.player) return;
    // Resume a slot held for a reconnecting player.
    const oldId = typeof m.token === 'string' ? tokens.get(m.token) : null;
    const old = oldId && players.get(oldId);
    if (old && !old.connected) {
      old.conn = conn; old.connected = true; old.dcAt = 0;
      state.player = old;
      conn.send({ t: 'welcome', id: old.id, token: old.token, name: old.name, resumed: true, version: VERSION, serverNow: now() });
      const room = rooms.get(old.room);
      if (room) {
        notice(room, `${old.name} reconnected`, 'join', old.id);
        if (!room.host || !players.get(room.host) || !players.get(room.host).connected) room.host = old.id;
        sendRoom(room);
        if (room.phase === 'countdown' || room.phase === 'playing') {
          const ps = room.order.map(id => players.get(id)).filter(Boolean);
          conn.send({ t: 'match', phase: room.phase, resume: true, map: room.settings.map, killTarget: room.settings.killTarget, timeLimit: room.settings.timeLimit,
            startsAt: room.startsAt, endsAt: room.endsAt, serverNow: now(), spawns: { [old.id]: old.pos }, players: ps.map(p => publicPlayer(p, room)),
            me: { hp: old.hp, alive: old.alive, score: old.score, deaths: old.deaths, respawnAt: old.respawnAt } });
          old.teleportUntil = now() + 1500;
        }
      }
      return;
    }
    const p = makePlayer(conn, m.name);
    if (m.loadout) setLoadout(p, m.loadout);
    state.player = p;
    conn.send({ t: 'welcome', id: p.id, token: p.token, name: p.name, resumed: false, version: VERSION, serverNow: now() });
    return;
  }
  const p = state.player;
  if (!p) { conn.send({ t: 'error', code: 'no-hello', msg: 'Say hello first.' }); return; }
  const room = p.room ? rooms.get(p.room) : null;
  switch (m.t) {
    case 'name': {
      if (room && room.phase !== 'lobby') return;
      p.name = cleanName(m.name);
      if (room) sendRoom(room);
      conn.send({ t: 'named', name: p.name });
      return;
    }
    case 'loadout': setLoadout(p, m.loadout); if (room && room.phase === 'lobby') sendRoom(room); return;
    case 'create': {
      const r = createRoom(false);
      const res = joinRoom(p, r);
      if (!res.ok) conn.send({ t: 'error', code: res.code, msg: res.msg });
      return;
    }
    case 'join': {
      const code = String(m.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
      const r = rooms.get(code);
      if (!r) { conn.send({ t: 'error', code: 'no-room', msg: `No room with code ${code || '(empty)'}.` }); return; }
      if (r === room) { sendRoom(r); return; }
      const res = joinRoom(p, r);
      if (!res.ok) conn.send({ t: 'error', code: res.code, msg: res.msg });
      return;
    }
    case 'quick': {
      // Public matchmaking: the fullest open public lobby, or a new one.
      const open = [...rooms.values()].filter(r => r.public && r.phase === 'lobby' && r.order.length < MAX_PLAYERS && r !== room)
        .sort((a, b) => b.order.length - a.order.length || a.created - b.created);
      const r = open[0] || createRoom(true);
      const res = joinRoom(p, r);
      if (!res.ok) conn.send({ t: 'error', code: res.code, msg: res.msg });
      else conn.send({ t: 'matched', code: r.code, created: !open[0] });
      return;
    }
    case 'leave': if (room) { leaveRoom(p, 'left'); conn.send({ t: 'left' }); } return;
    case 'ready': {
      if (!room || room.phase !== 'lobby') return;
      p.ready = !!m.ready;
      room.autoStartAt = 0;
      sendRoom(room);
      return;
    }
    case 'settings': {
      if (!room || room.host !== p.id || room.phase !== 'lobby') return;
      const s = m.settings || {};
      if (MAPS.includes(s.map)) room.settings.map = s.map;
      if (KILL_TARGETS.includes(s.killTarget)) room.settings.killTarget = s.killTarget;
      if (TIME_LIMITS.includes(s.timeLimit)) room.settings.timeLimit = s.timeLimit;
      // Changed settings: players confirm again.
      room.order.forEach(id => { const o = players.get(id); if (o && o.id !== room.host) o.ready = false; });
      sendRoom(room);
      return;
    }
    case 'start': {
      if (!room) return;
      if (room.host !== p.id) { conn.send({ t: 'error', code: 'not-host', msg: 'Only the host can start the match.' }); return; }
      const why = canStart(room);
      if (why) { conn.send({ t: 'error', code: 'cant-start', msg: why }); return; }
      startCountdown(room);
      return;
    }
    case 'st': {
      if (!room || room.phase !== 'playing' && room.phase !== 'countdown') return;
      const pos = vec(m.p), vel = vec(m.v);
      if (!pos || !vel || !finite(m.y) || !finite(m.pi)) return;
      const t = now();
      if (p.alive) {
        const dt = Math.max(0.03, (t - (p.lastState || t)) / 1000);
        const moved = dist(pos, p.pos);
        if (room.phase === 'countdown' && t < room.startsAt && moved > 2 && t > p.teleportUntil) {
          conn.send({ t: 'correct', p: p.pos }); return;   // frozen during countdown
        }
        if (t > p.teleportUntil && moved > MAX_SPEED * Math.min(dt, 0.5) + 10) {
          p.rejected++;
          conn.send({ t: 'correct', p: p.pos });
          p.lastState = t;
          return;
        }
        p.pos = pos; p.vel = vel;
        if (pos[1] < VOID_Y && room.phase === 'playing') {
          const credit = p.lastHitBy && t - p.lastHitAt < 6000 ? players.get(p.lastHitBy) : null;
          kill(room, p, credit && credit.room === room.code ? credit : p, 'void');
        }
      }
      p.yaw = m.y; p.pitch = Math.max(-1.6, Math.min(1.6, m.pi));
      p.flags = (m.f | 0) & 0xff; p.atk = (m.a | 0) & 0xffff;
      p.lastState = t;
      return;
    }
    case 'hit': {
      if (!room || room.phase !== 'playing') return;
      const target = players.get(m.to);
      const w = WEAPONS[m.w] ? m.w : null;
      const amt = Number(m.amt);
      const reject = why => { p.rejected++; conn.send({ t: 'reject', to: m.to, why }); };
      if (!w) return reject('weapon');
      if (!target || target.room !== room.code || target === p) return reject('target');
      if (!p.alive || !target.alive) return reject('dead');
      if (!finite(amt) || amt <= 0) return reject('amount');
      if (now() < target.protectUntil) return reject('protected');
      if (dist(p.pos, target.pos) > WEAPONS[w].range) return reject('range');
      const dmg = Math.min(WEAPONS[w].max, Math.round(amt));
      refill(p);
      if (p.bucket < dmg) return reject('rate');
      p.bucket -= dmg;
      p.protectUntil = 0;                 // attacking ends your own spawn protection
      target.hp = Math.max(0, target.hp - dmg);
      target.lastHitBy = p.id; target.lastHitAt = now();
      broadcast(room, { t: 'hit', from: p.id, to: target.id, amt: dmg, hp: target.hp, w });
      if (target.hp <= 0) kill(room, target, p, w);
      return;
    }
    case 'fx': {
      // Cosmetic relays (shot beams, grenade shells). Whitelisted fields, rate-limited.
      if (!room || room.phase !== 'playing' || !p.alive) return;
      const t = now();
      if (t - p.fxBudget.t > 1000) { p.fxBudget.t = t; p.fxBudget.n = 0; }
      if (++p.fxBudget.n > 40) return;
      const kind = m.k === 'beam' || m.k === 'shell' || m.k === 'slash' ? m.k : null;
      const a = vec(m.a), b = m.b ? vec(m.b) : null;
      if (!kind || !a || dist(a, p.pos) > 30) return;
      broadcast(room, { t: 'fx', from: p.id, k: kind, a, b, c: finite(m.c) ? m.c & 0xffffff : 0xff1e38, w: cleanId(m.w, 'ace'), s: cleanId(m.s, '') }, p.id);
      return;
    }
    default: return;
  }
}
function setLoadout(p, l) {
  if (!l || typeof l !== 'object') return;
  p.loadout = {
    gun: ['ace', 'phoenix', 'siege', 'revolt', 'monarch'].includes(l.gun) ? l.gun : 'ace',
    gunSkin: cleanId(l.gunSkin, ''), swordSkin: cleanId(l.swordSkin, ''), vfx: cleanId(l.vfx, 'default')
  };
}

// ---------------------------------------------------------------------------
// Tick: snapshots, match clock, respawns, disconnect grace
// ---------------------------------------------------------------------------
setInterval(() => {
  const t = now();
  for (const p of players.values()) {
    if (!p.connected && t - p.dcAt > RECONNECT_GRACE_MS) {
      // Slot expired: free it for good.
      if (p.room) leaveRoom(p, 'timeout');
      players.delete(p.id); tokens.delete(p.token);
    }
  }
  for (const room of rooms.values()) {
    const ps = room.order.map(id => players.get(id)).filter(Boolean);
    if (room.phase === 'lobby') {
      // Public lobbies start on their own once everyone is ready.
      if (room.public) {
        const allReady = ps.length >= MIN_PLAYERS && ps.every(p => p.connected && (p.ready || p.id === room.host));
        if (allReady && !room.autoStartAt) { room.autoStartAt = t + PUBLIC_AUTOSTART_MS; sendRoom(room); }
        if (!allReady && room.autoStartAt) { room.autoStartAt = 0; sendRoom(room); }
        if (room.autoStartAt && t >= room.autoStartAt) startCountdown(room);
      }
      continue;
    }
    if (room.phase === 'results') { if (t >= room.resultsUntil) backToLobby(room); continue; }
    if (room.phase === 'countdown' && t >= room.startsAt) { room.phase = 'playing'; broadcast(room, { t: 'go', serverNow: t, endsAt: room.endsAt }); }
    if (room.phase === 'playing') {
      for (const p of ps) {
        if (!p.alive && p.respawnAt && t >= p.respawnAt) {
          p.alive = true; p.hp = 100; p.pos = spawnFor(room, p); p.vel = [0, 0, 0]; p.respawnAt = 0;
          p.protectUntil = t + SPAWN_PROTECT_MS; p.teleportUntil = t + 1500; p.lastHitBy = null;
          broadcast(room, { t: 'respawn', id: p.id, p: p.pos, hp: p.hp });
        }
      }
      if (t >= room.endsAt) { endMatch(room, 'time'); continue; }
      if (activeCount(room) < MIN_PLAYERS) { endMatch(room, 'not-enough-players'); continue; }
    }
    if (room.phase === 'playing' || room.phase === 'countdown') {
      broadcast(room, {
        t: 's', n: t, left: Math.max(0, room.endsAt - t),
        ps: ps.map(p => [p.id, +p.pos[0].toFixed(2), +p.pos[1].toFixed(2), +p.pos[2].toFixed(2), +p.vel[0].toFixed(1), +p.vel[1].toFixed(1), +p.vel[2].toFixed(1),
          +p.yaw.toFixed(3), +p.pitch.toFixed(3), p.flags, p.atk, p.hp, p.alive ? 1 : 0, p.connected ? 1 : 0, p.score, p.deaths])
      }, null, true);
    }
  }
}, TICK_MS);

// Heartbeat + idle cleanup.
setInterval(() => {
  const t = now();
  for (const c of conns) { if (t - c.lastSeen > IDLE_TIMEOUT_MS) c.kill(1001); else c.ping(); }
}, 8000);

// ---------------------------------------------------------------------------
// HTTP + upgrade
// ---------------------------------------------------------------------------
const conns = new Set();
const server = http.createServer((req, res) => {
  const body = JSON.stringify({ name: 'redliner-mp', version: VERSION, ok: true, rooms: rooms.size, players: [...players.values()].filter(p => p.connected).length,
    publicLobbies: [...rooms.values()].filter(r => r.public && r.phase === 'lobby').map(r => ({ players: r.order.length, max: MAX_PLAYERS })) });
  res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' });
  res.end(body);
});
server.on('upgrade', (req, socket) => {
  const key = req.headers['sec-websocket-key'];
  if (!key || String(req.headers.upgrade).toLowerCase() !== 'websocket') { socket.end('HTTP/1.1 400 Bad Request\r\n\r\n'); return; }
  const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  socket.write(['HTTP/1.1 101 Switching Protocols', 'Upgrade: websocket', 'Connection: Upgrade', `Sec-WebSocket-Accept: ${accept}`, '', ''].join('\r\n'));
  const conn = new Conn(socket);
  const state = { player: null };
  conns.add(conn);
  conn.onmessage = m => handle(conn, state, m);
  conn.onclose = () => {
    conns.delete(conn);
    const p = state.player;
    if (!p || p.conn !== conn) return;
    p.connected = false; p.dcAt = now();
    const room = rooms.get(p.room);
    if (room) {
      p.ready = false;
      notice(room, `${p.name} disconnected · holding their slot for ${Math.round(RECONNECT_GRACE_MS / 1000)}s`, 'warn');
      if (room.host === p.id) migrateHost(room);
      room.autoStartAt = 0;
      sendRoom(room);
    }
  };
});
server.listen(PORT, () => console.log(`REDLINER multiplayer server ${VERSION} listening on :${PORT}`));
module.exports = { server };
