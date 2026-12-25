'use strict';
// REDLINER multiplayer server v2.6 — game logic.
// The server is the referee: rooms, matchmaking, ranked ratings, clans,
// Contract Value, the match clock, health, damage, parries, tags, kills,
// scores and respawns are all decided here. Clients send movement and claims.
const crypto = require('crypto');
const store = require('./store');

const VERSION = '2.15.2';
const PROTOCOL = 2;
const RECONNECT_GRACE_MS = Number(process.env.RECONNECT_GRACE_MS) || 30000;
const QUEUE_GRACE_MS = 8000;
const TICK_MS = 50;
const RESPAWN_MS = Number(process.env.RESPAWN_MS) || 3000;
const SPAWN_PROTECT_MS = Number(process.env.SPAWN_PROTECT_MS) || 1500;
const COUNTDOWN_MS = Number(process.env.COUNTDOWN_MS) || 4000;
const RESULTS_MS = Number(process.env.RESULTS_MS) || 9000;
const QP_BOT_FILL_MS = Number(process.env.QP_BOT_FILL_MS) || 8000;
const QP_RELAX_MS = Number(process.env.QP_RELAX_MS) || 45000;
const PARRY_WINDOW_MS = 260, PARRY_TIRED_MS = [260, 260, 190, 145, 120];   // by parries in a row that caught nothing
const VOID_Y = -80;
const MAX_SPEED = 260;
const MOVE_BANK = 420;   // how far a delayed burst of messages may carry a pilot at once
const MAPS = ['tokyo', 'neon', 'ruins', 'harbor', 'forest'];
const SPAWNS = [[-55, 4, -55], [55, 4, -55], [0, 12, 0], [-68, 13, 0], [68, 13, 0], [0, 4, -75], [0, 14, 62],
  [-125, 1, -50], [125, 1, -50], [-125, 1, 50], [125, 1, 50], [-50, 1, -125], [50, 1, -125], [-75, 1, 110], [50, 1, 125]];
const TEAM_SPAWNS = [[[-55, 4, -55], [-68, 13, 0], [-125, 1, -50], [-125, 1, 50], [-75, 1, 110]], [[55, 4, -55], [68, 13, 0], [125, 1, -50], [125, 1, 50], [50, 1, 125]]];
const own = (o, k) => (typeof k === 'string' && Object.prototype.hasOwnProperty.call(o, k) ? o[k] : undefined);
const MODES = {
  ffa: { id: 'ffa', label: 'Free-for-All', teams: false, min: 2, max: 10, qp: 6, kill: 15, time: 300 },
  tdm: { id: 'tdm', label: 'Teams', teams: true, min: 2, max: 10, qp: 4, kill: 20, time: 300 },
  tag: { id: 'tag', label: 'Tag', teams: false, tag: true, min: 2, max: 10, qp: 6, rounds: 3, roundTime: 75 }
};
const RANKED = {
  '1v1': { mode: 'ffa', size: 2, kill: 7, time: 300 },
  '2v2': { mode: 'tdm', size: 4, kill: 15, time: 360 }
};
const WEAPONS = {
  ace: { max: 72, range: 290, parry: true }, phoenix: { max: 82, range: 260, parry: false },
  siege: { max: 16, range: 110, parry: true }, revolt: { max: 20, range: 210, parry: true },
  monarch: { max: 175, range: 350, parry: true }, redliner: { max: 45, range: 26, parry: true },
  melee: { max: 65, range: 32, parry: true },
  botmelee: { max: 20, range: 14, parry: true, bot: true }, botgun: { max: 26, range: 180, parry: true, bot: true }
};
const DPS_BUCKET = 320, DPS_REFILL = 240;
const ID_RE = /^[a-z0-9-]{1,48}$/;
const BOT_NAMES = ['Vanta', 'Kestrel', 'Rook', 'Siren', 'Nyx', 'Jolt', 'Halcyon', 'Ronin', 'Ember', 'Cipher', 'Wraith', 'Talon', 'Volt', 'Mirage'];
const GUNS = ['ace', 'phoenix', 'siege', 'revolt', 'monarch'];
// Contract Value rules (server-side only).
const CV = { participation: 20, humanKill: 10, win: 40, rankedMultiplier: 2, matchCap: 300, dailyCap: 2000, minHumans: 2 };
const CLAN_MAX = 20;

const now = () => Date.now();
const rid = n => crypto.randomBytes(n).toString('hex');
const finite = v => typeof v === 'number' && Number.isFinite(v);
const vec = a => (Array.isArray(a) && a.length === 3 && a.every(finite) && a.every(x => Math.abs(x) < 5000) ? a : null);
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]);
const cleanId = (v, d) => (typeof v === 'string' && ID_RE.test(v) ? v : d);
function cleanName(raw) {
  const s = String(raw || '').replace(/[^A-Za-z0-9 _\-]/g, '').replace(/\s+/g, ' ').trim().slice(0, 16);
  return s.length >= 2 && !chatProfane(s) ? s : `PILOT-${1000 + Math.floor(Math.random() * 9000)}`;
}
const CODE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
function code(len, taken) {
  for (;;) {
    const b = crypto.randomBytes(len); let c = '';
    for (let i = 0; i < len; i++) c += CODE_ALPHABET[b[i] % CODE_ALPHABET.length];
    if (!taken(c)) return c;
  }
}

// ---------------------------------------------------------------------------
// Ranks
// ---------------------------------------------------------------------------
const TIERS = [['BRONZE', 0], ['SILVER', 900], ['GOLD', 1100], ['PLATINUM', 1300], ['DIAMOND', 1500], ['REDLINE', 1700]];
const PLACEMENT_GAMES = 3;
// Developer pilot IDs: infinite MMR (Redline), every title. Set REDLINER_ADMINS="ID1,ID2" to change the list.
const ADMIN_TAGS = new Set(String(process.env.REDLINER_ADMINS || 'T2XS5TRH,BGTF4FWD,H3GK539J,TMPZCK9S,48XFM43B').split(',').map(x => x.trim().toUpperCase()).filter(Boolean));
const ADMIN_MMR = 1000000;        // shown as ∞
const ADMIN_EFFECTIVE_MMR = 1200; // what opponents' Elo maths uses for a developer
const isAdmin = prof => !!(prof && ADMIN_TAGS.has(prof.tag));
function applyAdmin(prof) {
  if (!isAdmin(prof)) return prof;
  for (const q of ['1v1', '2v2']) { const r = prof.ranked[q]; r.mmr = ADMIN_MMR; r.peak = ADMIN_MMR; r.games = Math.max(r.games, PLACEMENT_GAMES); }
  return prof;
}
const eloRating = (prof, q) => (isAdmin(prof) ? ADMIN_EFFECTIVE_MMR : prof.ranked[q].mmr);
// Titles. Ranked, clan and developer titles are checked here; the rest are earned in single-player and are cosmetic.
const TITLE_RULES = {
  'rank-bronze': { rank: 0 }, 'rank-silver': { rank: 1 }, 'rank-gold': { rank: 2 }, 'rank-platinum': { rank: 3 }, 'rank-diamond': { rank: 4 }, 'rank-redline': { rank: 5 },
  'contract-operative': { clan: 2 }, 'syndicate-veteran': { clan: 5 }, 'redline-syndicate': { clan: 8 },
  'clan-vanguard': { clan: 15 }, 'syndicate-warlord': { clan: 25 }, 'shadow-council': { clan: 40 }, 'syndicate-immortal': { clan: 100 },
  'the-architect': { admin: true }, 'patron': { supporter: true },
  'ach-executioner': {}, 'ach-ace-pilot': {}, 'ach-mach-breaker': {}, 'ach-countermaster': {}, 'ach-bladebound': {}, 'ach-world-ender': {},
  'lvl-10': {}, 'lvl-25': {}, 'lvl-50': {}, 'lvl-75': {}, 'lvl-100': {}, 'pass-initiate': {}, 'pass-breaker': {}, 'pass-legend': {}
};
// The Supporter Pack is a purchase, so only pilots whose account owns it may show it. accounts.js fills this in.
const supporters = new Set(), PACK_LOOKS = new Set(['skin-prism-patron', 'vfx-patrons-salute']);
const isSupporter = prof => !!prof && (supporters.has(prof.id) || isAdmin(prof));
function peakTier(prof) {
  if (isAdmin(prof)) return TIERS.length - 1;
  let best = -1;
  for (const q of ['1v1', '2v2']) {
    const r = prof.ranked[q]; if (r.games < PLACEMENT_GAMES) continue;
    let t = 0; for (let i = 0; i < TIERS.length; i++) if (r.peak >= TIERS[i][1]) t = i; best = Math.max(best, t);
  }
  return best;
}
function titleAllowed(p, id) {
  const rule = own(TITLE_RULES, id); if (!rule) return false;
  const prof = p.profile;
  if (rule.admin) return isAdmin(prof);
  if (rule.supporter) return isSupporter(prof);
  if (isAdmin(prof)) return true;
  if (rule.rank !== undefined) return !!prof && peakTier(prof) >= rule.rank;
  if (rule.clan !== undefined) { const c = prof && prof.clan && store.data.clans[prof.clan]; return !!c && clanLevel(c.cv) >= rule.clan; }
  return true;
}
function rankOf(r) {
  if (!r || r.games < PLACEMENT_GAMES) return { tier: 'UNRANKED', division: '', label: r && r.games ? `PLACEMENT ${r.games}/${PLACEMENT_GAMES}` : 'UNRANKED', mmr: r ? r.mmr : 1000 };
  let t = 0;
  for (let i = 0; i < TIERS.length; i++) if (r.mmr >= TIERS[i][1]) t = i;
  if (t === TIERS.length - 1) return { tier: TIERS[t][0], division: '', label: TIERS[t][0], mmr: r.mmr };
  const lo = TIERS[t][1] || 700, hi = TIERS[t + 1][1], span = (hi - lo) / 3;
  const div = r.mmr < lo + span ? 'III' : r.mmr < lo + span * 2 ? 'II' : 'I';
  return { tier: TIERS[t][0], division: div, label: `${TIERS[t][0]} ${div}`, mmr: r.mmr };
}
function bestRank(prof) {
  const a = rankOf(prof.ranked['1v1']), b = rankOf(prof.ranked['2v2']);
  const score = r => (r.tier === 'UNRANKED' ? -1 : r.mmr);
  return score(a) >= score(b) ? a : b;
}
// The rank a pilot chose to show: a tier they have reached, 'NONE', or their live rank. Leaderboards always use the live one.
const shownRank = (prof, id) => (id === 'NONE' ? id : TIERS.findIndex(t => t[0] === id) >= 0 && TIERS.findIndex(t => t[0] === id) <= peakTier(prof) ? id : '');
function wornRank(prof) { const id = shownRank(prof, prof.showRank); return id === 'NONE' ? '' : id || bestRank(prof).label; }
// Clan level from Contract Value: 0, 500, 1500, 3000, 5000, ...
const CLAN_LEVEL_MAX = 100;
function clanLevel(cv) { let l = 1; while (l < CLAN_LEVEL_MAX && cv >= 250 * l * (l + 1)) l++; return l; }
// Nameplate: 1 glows from level 3, 2 is gold from 20, 3 is diamond from 60.
function clanGlow(p) { const c = p.profile && p.profile.clan && store.data.clans[p.profile.clan], l = c ? clanLevel(c.cv) : 0; return l >= 60 ? 3 : l >= 20 ? 2 : l >= 3 ? 1 : 0; }
function clanNext(level) { return 250 * level * (level + 1); }

// ---------------------------------------------------------------------------
// State
// ---------------------------------------------------------------------------
const players = new Map();   // session id -> player (humans and bots)
const tokens = new Map();    // session token -> id
const byProfile = new Map(); // profile id -> session id
const rooms = new Map();     // room id -> room
const qpQueues = new Map();  // `${mode}|${bots}` -> [room ids forming]
const rankedQueue = [];      // { pid, queue, mmr, since }
let serial = 0;

function profileId(key) { return crypto.createHash('sha256').update(`redliner:${key}`).digest('hex').slice(0, 20); }
function profileFor(key) {
  const pid = profileId(key);
  let prof = store.data.profiles[pid];
  if (!prof) {
    let tag;
    do { tag = code(8, t => Object.values(store.data.profiles).some(p => p.tag === t)); } while (!tag);
    prof = store.data.profiles[pid] = {
      id: pid, tag, name: '', created: now(), clan: null, invites: [], cv: 0, cvDay: { day: '', amount: 0 },
      ranked: { '1v1': { mmr: 1000, games: 0, wins: 0, losses: 0, draws: 0, peak: 1000, streak: 0 }, '2v2': { mmr: 1000, games: 0, wins: 0, losses: 0, draws: 0, peak: 1000, streak: 0 } },
      stats: { matches: 0, wins: 0, kills: 0, deaths: 0, rankedMatches: 0 }
    };
    store.dirty();
  }
  return prof;
}
// ---------------------------------------------------------------------------
// Signed backups
// Render's free plan wipes the disk whenever the server sleeps or restarts.
// Each player's game keeps a copy of their profile (rank, CV, stats, clan),
// signed with a key only the server knows. When the server comes back without
// a record of that player, it restores them from the copy. The signature means
// a player can't edit their own rank or CV, and a copy is only used when the
// server has no record of its own.
// ---------------------------------------------------------------------------
const BACKUP_SECRET = process.env.REDLINER_SECRET
  || (process.env.RENDER_SERVICE_ID ? crypto.createHash('sha256').update(`redliner-backup|${process.env.RENDER_SERVICE_ID}|${process.env.RENDER_SERVICE_NAME || ''}`).digest('hex') : '')
  || crypto.randomBytes(32).toString('hex');
const BACKUP_SIGNING = process.env.REDLINER_SECRET ? 'secret' : process.env.RENDER_SERVICE_ID ? 'render-service' : 'per-boot';
const BACKUP_MAX = 48000;
function backupSign(body) { return crypto.createHmac('sha256', BACKUP_SECRET).update(body).digest('base64url'); }
function clanSnapshot(c) {
  return { id: c.id, name: c.name, tag: c.tag, description: c.description, open: c.open, created: c.created, cv: c.cv,
    members: c.members.slice(0, 20), roles: c.roles, contrib: c.contrib, log: (c.log || []).slice(0, 12), at: now() };
}
function backupFor(prof) {
  const clan = prof.clan && store.data.clans[prof.clan];
  const data = { v: 1, pid: prof.id, tag: prof.tag, name: prof.name, created: prof.created, cv: prof.cv, cvDay: prof.cvDay, ranked: prof.ranked, stats: prof.stats, ac: prof.ac, chat: prof.chat, prestige: prof.prestige || 0, frame: prof.frame || '', showRank: prof.showRank || '',
    clan: clan ? clanSnapshot(clan) : null, at: now() };
  const body = Buffer.from(JSON.stringify(data)).toString('base64url');
  return `${body}.${backupSign(body)}`;
}
function backupRead(blob) {
  if (typeof blob !== 'string' || blob.length > BACKUP_MAX) return null;
  const dot = blob.lastIndexOf('.'); if (dot < 1) return null;
  const body = blob.slice(0, dot), sig = blob.slice(dot + 1);
  const want = backupSign(body);
  if (sig.length !== want.length || !crypto.timingSafeEqual(Buffer.from(sig), Buffer.from(want))) return null;
  try { const d = JSON.parse(Buffer.from(body, 'base64url').toString('utf8')); return d && d.v === 1 ? d : null; } catch (e) { return null; }
}
const num = (v, lo, hi, d) => Number.isFinite(Number(v)) ? Math.max(lo, Math.min(hi, Number(v))) : d;
function cleanRanked(r) {
  const out = {};
  for (const q of ['1v1', '2v2']) {
    const x = (r && r[q]) || {};
    out[q] = { mmr: num(x.mmr, 0, 5000, 1000), games: num(x.games, 0, 1e7, 0), wins: num(x.wins, 0, 1e7, 0), losses: num(x.losses, 0, 1e7, 0), draws: num(x.draws, 0, 1e7, 0), peak: num(x.peak, 0, 5000, 1000), streak: num(x.streak, 0, 1e6, 0) };
  }
  return out;
}
// Restores a profile (and its clan, if the server lost that too) from a verified backup.
function restoreFromBackup(pid, d) {
  if (store.data.profiles[pid] || !d || d.pid !== pid) return false;
  const tagTaken = t => Object.values(store.data.profiles).some(p => p.tag === t);
  let tag = typeof d.tag === 'string' && /^[A-Z0-9]{8}$/.test(d.tag) && !tagTaken(d.tag) ? d.tag : '';
  while (!tag) tag = code(8, tagTaken);
  const s = d.stats || {};
  const prof = store.data.profiles[pid] = {
    id: pid, tag, name: typeof d.name === 'string' ? d.name.slice(0, 16) : '', created: num(d.created, 0, 9e15, now()), clan: null, invites: [],
    cv: num(d.cv, 0, 1e9, 0), cvDay: { day: d.cvDay && typeof d.cvDay.day === 'string' ? d.cvDay.day.slice(0, 10) : '', amount: num(d.cvDay && d.cvDay.amount, 0, CV.dailyCap, 0) },
    ranked: cleanRanked(d.ranked),
    stats: { matches: num(s.matches, 0, 1e7, 0), wins: num(s.wins, 0, 1e7, 0), kills: num(s.kills, 0, 1e9, 0), deaths: num(s.deaths, 0, 1e9, 0), rankedMatches: num(s.rankedMatches, 0, 1e7, 0) },
    restored: now()
  };
  Object.assign(prof, cleanBadge(d)); prof.showRank = shownRank(prof, d.showRank);
  if (d.chat) prof.chat = { n: num(d.chat.n, 0, 1000, 0), until: num(d.chat.until, 0, 9e15, 0), ban: d.chat.ban === true, at: num(d.chat.at, 0, 9e15, 0) };
  if (d.ac) prof.ac = { n: num(d.ac.n, 0, 1000, 0), until: num(d.ac.until, 0, 9e15, 0) };
  const snap = d.clan;
  if (snap && typeof snap.id === 'string' && Array.isArray(snap.members) && snap.members.includes(pid)) {
    const clans = store.data.clans;
    let c = clans[snap.id];
    const clash = Object.values(clans).some(x => x.id !== snap.id && (x.name.toLowerCase() === String(snap.name).toLowerCase() || x.tag === snap.tag));
    if (!c && !clash) {
      const members = snap.members.filter(x => typeof x === 'string').slice(0, 20);
      const roles = {}; members.forEach(x => { roles[x] = ['leader', 'officer', 'member'].includes(snap.roles && snap.roles[x]) ? snap.roles[x] : 'member'; });
      if (!members.some(x => roles[x] === 'leader')) roles[members[0]] = 'leader';
      const contrib = {}; members.forEach(x => { contrib[x] = num(snap.contrib && snap.contrib[x], 0, 1e9, 0); });
      c = clans[snap.id] = { id: snap.id, name: String(snap.name).slice(0, 20), tag: String(snap.tag).slice(0, 4), description: String(snap.description || '').slice(0, 140), open: !!snap.open,
        created: num(snap.created, 0, 9e15, now()), cv: num(snap.cv, 0, 1e12, 0), members, roles, contrib, invited: [], log: Array.isArray(snap.log) ? snap.log.slice(0, 12) : [], restoredAt: num(snap.at, 0, 9e15, 0) };
      c.log.unshift({ at: now(), msg: 'Clan restored after a server restart' });
    } else if (c && c.restoredAt) {
      // Clan was itself restored from someone's (possibly older) copy: take the newer numbers and bring this member back.
      if (num(snap.at, 0, 9e15, 0) > c.restoredAt) {
        c.cv = Math.max(c.cv, num(snap.cv, 0, 1e12, 0));
        for (const x of Object.keys(snap.contrib || {})) if (c.members.includes(x) || x === pid) c.contrib[x] = Math.max(c.contrib[x] || 0, num(snap.contrib[x], 0, 1e9, 0));
        c.restoredAt = num(snap.at, 0, 9e15, 0);
      }
      if (!c.members.includes(pid) && c.members.length < 20) { c.members.push(pid); c.roles[pid] = ['officer', 'member'].includes(snap.roles && snap.roles[pid]) ? snap.roles[pid] : 'member'; c.contrib[pid] = Math.max(c.contrib[pid] || 0, num(snap.contrib && snap.contrib[pid], 0, 1e9, 0)); }
    }
    if (c && c.members.includes(pid)) prof.clan = c.id;
  }
  store.dirty();
  return true;
}
function profilePayload(prof) {
  applyAdmin(prof);
  const clan = prof.clan && store.data.clans[prof.clan];
  return {
    admin: isAdmin(prof),
    backup: backupFor(prof),
    t: 'profile', tag: prof.tag, name: prof.name, cv: prof.cv, cvToday: prof.cvDay.day === today() ? prof.cvDay.amount : 0, cvDailyCap: CV.dailyCap,
    ranked: { '1v1': { ...prof.ranked['1v1'], rank: rankOf(prof.ranked['1v1']) }, '2v2': { ...prof.ranked['2v2'], rank: rankOf(prof.ranked['2v2']) } },
    rank: bestRank(prof), stats: prof.stats,
    clan: clan ? clanSummary(clan, prof.id) : null,
    invites: prof.invites.map(id => store.data.clans[id]).filter(Boolean).map(c => ({ id: c.id, name: c.name, tag: c.tag, members: c.members.length }))
  };
}
function today() { return new Date().toISOString().slice(0, 10); }
function makePlayer(conn, name) {
  const p = {
    id: `p${++serial}`, token: rid(16), name: cleanName(name), baseName: '', conn, connected: true, dcAt: 0, bot: false, profile: null,
    room: null, ready: false, team: 0, queue: null,
    loadout: { gun: 'ace', gunSkin: '', swordSkin: '', vfx: 'default' },
    pos: [0, 14, 62], vel: [0, 0, 0], yaw: 0, pitch: 0, flags: 0, atk: 0, lastState: 0,
    hp: 100, alive: true, score: 0, deaths: 0, humanKills: 0, respawnAt: 0, protectUntil: 0, teleportUntil: 0, parryUntil: 0, parryGraceFrom: null, parryGraceUntil: 0,
    bucket: DPS_BUCKET, bucketAt: now(), lastHitBy: null, lastHitAt: 0, rejected: 0, fxBudget: { t: 0, n: 0 }, stunUntil: 0
  };
  p.baseName = p.name;
  players.set(p.id, p);
  tokens.set(p.token, p.id);
  return p;
}
function makeBot(room, difficulty) {
  const used = new Set(room.order.map(id => players.get(id)).filter(Boolean).map(o => o.name));
  let name = BOT_NAMES.find(n => !used.has(`BOT ${n}`)) || `${room.order.length}`;
  const b = makePlayer(null, `BOT ${name}`);
  b.name = `BOT ${name}`; b.bot = true; b.connected = true; b.difficulty = difficulty || 'normal';
  b.loadout = { gun: GUNS[Math.floor(Math.random() * GUNS.length)], gunSkin: '', swordSkin: '', vfx: 'default' };
  tokens.delete(b.token);
  return b;
}
function clanTagOf(p) {
  if (!p.profile) return '';
  const c = p.profile.clan && store.data.clans[p.profile.clan];
  return c ? c.tag : '';
}
function publicPlayer(p, room) {
  return {
    id: p.id, name: p.name, ready: p.ready, connected: p.connected, host: room.host === p.id, bot: p.bot, team: p.team,
    score: p.score, deaths: p.deaths, loadout: p.loadout, clanTag: clanTagOf(p),
    rank: p.profile ? wornRank(p.profile) : '', glow: clanGlow(p)
  };
}
const humans = room => room.order.map(id => players.get(id)).filter(p => p && !p.bot);
const members = room => room.order.map(id => players.get(id)).filter(Boolean);
function roomState(room) {
  return {
    t: 'room', id: room.id, kind: room.kind, code: room.kind === 'party' ? room.code : '', host: room.host, phase: room.phase,
    max: room.settings.size, min: MODES[room.settings.mode].min, settings: room.settings, ranked: room.ranked || null,
    players: members(room).map(p => publicPlayer(p, room)), formingSince: room.formingSince || 0, botFillAt: room.botFillAt || 0,
    startsAt: room.startsAt || 0, endsAt: room.endsAt || 0, serverNow: now()
  };
}
// Serialize once per broadcast (not once per recipient).
function broadcast(room, msg, except = null, droppable = false) {
  const text = JSON.stringify(msg);
  for (const id of room.order) {
    const p = players.get(id);
    if (p && !p.bot && p.connected && p.id !== except) p.conn.sendText(text, droppable);
  }
}
const sendRoom = room => broadcast(room, roomState(room));
const notice = (room, msg, kind = 'info', except = null) => broadcast(room, { t: 'notice', msg, kind }, except);
function send(p, msg) { if (p && !p.bot && p.connected && p.conn) p.conn.send(msg); }
function sendProfile(p) { if (p && p.profile) send(p, profilePayload(p.profile)); }

// ---------------------------------------------------------------------------
// Rooms
// ---------------------------------------------------------------------------
function createRoom(kind, settings) {
  const id = code(6, c => rooms.has(c));
  const mode = own(MODES, settings.mode) ? settings.mode : 'ffa';
  const room = {
    id, kind, code: kind === 'party' ? code(5, c => [...rooms.values()].some(r => r.code === c)) : '', host: null, phase: kind === 'party' ? 'lobby' : 'forming', order: [],
    settings: { mode, map: MAPS.includes(settings.map) ? settings.map : MAPS[Math.floor(Math.random() * MAPS.length)], killTarget: settings.killTarget || MODES[mode].kill || 15,
      timeLimit: settings.timeLimit || MODES[mode].time || 300, size: settings.size || MODES[mode].qp, bots: !!settings.bots, botDifficulty: settings.botDifficulty || 'normal' },
    created: now(), formingSince: now(), botFillAt: 0, startsAt: 0, endsAt: 0, resultsUntil: 0, botAuth: null, tag: null, teamScores: [0, 0], ranked: settings.ranked || null, ended: false
  };
  rooms.set(id, room);
  return room;
}
function addToRoom(p, room) {
  room.order.push(p.id);
  p.room = room.id; p.ready = false; p.score = 0; p.deaths = 0; p.humanKills = 0;
  if (room.kind === 'party' && !room.host && !p.bot) room.host = p.id;
}
function uniqueName(p, room) {
  p.name = p.baseName || p.name;   // drop a number picked up in an earlier room
  const taken = new Set(members(room).filter(o => o !== p).map(o => o.name.toLowerCase()));
  if (!taken.has(p.name.toLowerCase())) return;
  let i = 2; const base = p.name.slice(0, 13);
  while (taken.has(`${base} ${i}`.toLowerCase())) i++;
  p.name = `${base} ${i}`;
}
function joinParty(p, room) {
  if (room.order.length >= room.settings.size) return { ok: false, code: 'full', msg: `That party is full (${room.settings.size}/${room.settings.size}).` };
  if (room.phase !== 'lobby') return { ok: false, code: 'in-progress', msg: 'That party is in a match. Try again when it returns to the lobby.' };
  leaveCurrent(p);
  uniqueName(p, room);
  addToRoom(p, room);
  notice(room, `${p.name} joined the party`, 'join', p.id);
  sendRoom(room);
  return { ok: true };
}
function removeFromRoom(p, reason) {
  const room = rooms.get(p.room);
  p.room = null; p.ready = false;
  if (!room) return;
  if (room.ranked && p.profile && (room.phase === 'playing' || room.phase === 'countdown')) room.departed[p.id] = { id: p.id, profile: p.profile, team: p.team, name: p.name };
  room.order = room.order.filter(id => id !== p.id);
  if (room.botAuth === p.id) assignBotAuth(room);
  if (room.host === p.id) migrateHost(room);
  if (room.tag) room.tag.its.delete(p.id);
  if (humans(room).length === 0) { closeRoom(room); return; }
  if (reason !== 'silent') notice(room, reason === 'timeout' ? `${p.name} lost connection and was removed` : `${p.name} left`, 'leave');
  if (room.phase === 'playing' || room.phase === 'countdown') {
    broadcast(room, { t: 'gone', id: p.id });
    if (room.tag && room.tag.its.size === 0) pickIts(room, true);
    checkPlayable(room);
  }
  if (room.phase === 'forming' || room.phase === 'lobby' || room.phase === 'playing' || room.phase === 'countdown') sendRoom(room);
}
function leaveCurrent(p, reason = 'left') {
  leaveRankedQueue(p);
  if (p.room) removeFromRoom(p, reason);
}
function closeRoom(room) {
  for (const id of room.order) { const o = players.get(id); if (o && o.bot) players.delete(o.id); }
  rooms.delete(room.id);
  for (const list of qpQueues.values()) { const i = list.indexOf(room.id); if (i >= 0) list.splice(i, 1); }
}
function migrateHost(room) {
  if (room.kind !== 'party') { room.host = null; return; }
  const hs = humans(room);
  const next = hs.find(o => o.connected && o.id !== room.host) || hs.find(o => o.id !== room.host);
  const old = players.get(room.host);
  room.host = next ? next.id : null;
  if (next) { next.ready = false; notice(room, `${next.name} is now the party leader${old ? ` (${old.name} ${old.connected ? 'left' : 'disconnected'})` : ''}`, 'host'); }
}
function assignBotAuth(room) {
  const prev = room.botAuth;
  const next = humans(room).find(o => o.connected && o.id !== prev) || humans(room).find(o => o.connected);
  room.botAuth = next ? next.id : null; room.botsAt = now();
  if (room.botAuth !== prev && (room.phase === 'playing' || room.phase === 'countdown')) broadcast(room, { t: 'botauth', id: room.botAuth });
}
function wakeBots(room, t) {
  if (t - (room.botsAt || (room.botsAt = t)) < 1500 || !members(room).some(p => p.bot && p.alive)) return;
  const next = humans(room).find(o => o.id !== room.botAuth && o.connected && t - (o.lastState || 0) < 700);
  if (!next) return;
  room.botAuth = next.id; room.botsAt = t; broadcast(room, { t: 'botauth', id: next.id });
}
function activeHumans(room) { return humans(room).filter(p => p.connected || now() - p.dcAt < RECONNECT_GRACE_MS); }

// ---------------------------------------------------------------------------
// Quick Play (hostless)
// ---------------------------------------------------------------------------
function quickPlay(p, mode, bots) {
  if (!own(MODES, mode)) mode = 'ffa';
  leaveCurrent(p, 'silent');
  const key = `${mode}|${bots ? 1 : 0}`;
  const list = qpQueues.get(key) || [];
  qpQueues.set(key, list);
  // Fullest forming lobby with space; never a running or full one.
  const open = list.map(id => rooms.get(id)).filter(r => r && r.phase === 'forming' && r.order.length < r.settings.size)
    .sort((a, b) => b.order.length - a.order.length || a.created - b.created);
  let room = open[0];
  if (!room) {
    room = createRoom('quick', { mode, bots, size: MODES[mode].qp, killTarget: MODES[mode].kill, timeLimit: MODES[mode].time });
    list.push(room.id);
  }
  uniqueName(p, room);
  addToRoom(p, room);
  if (room.settings.bots && !room.botFillAt) room.botFillAt = now() + QP_BOT_FILL_MS;
  notice(room, `${p.name} found the match`, 'join', p.id);
  sendRoom(room);
  send(p, { t: 'matched', kind: 'quick', mode, bots: !!bots });
}

// ---------------------------------------------------------------------------
// Ranked
// ---------------------------------------------------------------------------
// Locked someone by mistake? Put their pilot tag in REDLINER_PARDON (comma separated) and restart: the lock is lifted here and in their game.
const PARDONED = [...new Set(String(process.env.REDLINER_PARDON || '').split(',').map(x => x.trim().toUpperCase()).filter(x => /^[A-Z0-9]{8}$/.test(x)))];
function lockedUntil(p) { const ac = p.profile && p.profile.ac; return AC_ON && !PARDONED.includes(p.profile && p.profile.tag) && ac && ac.until > now() ? ac.until : 0; }
function lockLeft(until) { const h = Math.max(1, Math.ceil((until - now()) / 3600000)); return h > 48 ? `${Math.ceil(h / 24)} days` : `${h} hour${h === 1 ? '' : 's'}`; }
function sendLocked(p) { const until = lockedUntil(p); send(p, { t: 'error', code: 'locked', until, n: p.profile.ac.n, msg: `You are locked out of online play for another ${lockLeft(until)}.` }); }
const LOCKED_ACTIONS = new Set(['quick', 'ranked', 'create', 'join', 'clan', 'course']);
function rankedBlock(p) {
  if (BUILD_CHECK && !p.verified) return 'Ranked needs the official, unmodified Chromatic Edge file (latest version).';
  return '';
}
function joinRankedQueue(p, queue) {
  if (!own(RANKED, queue)) return send(p, { t: 'error', code: 'bad-queue', msg: 'Ranked supports 1v1 and 2v2 only.' });
  if (!p.profile) return send(p, { t: 'error', code: 'no-profile', msg: 'Ranked needs a profile.' });
  const blocked = rankedBlock(p);
  if (blocked) return send(p, { t: 'error', code: 'ranked-locked', msg: blocked });
  leaveCurrent(p, 'silent');
  rankedQueue.push({ pid: p.id, queue, mmr: p.profile.ranked[queue].mmr, since: now() });
  p.queue = queue;
  send(p, { t: 'queued', queue, mmr: applyAdmin(p.profile).ranked[queue].mmr, since: now() });
}
function leaveRankedQueue(p) {
  const i = rankedQueue.findIndex(e => e.pid === p.id);
  if (i >= 0) { rankedQueue.splice(i, 1); send(p, { t: 'unqueued' }); }
  p.queue = null;
}
const rankWindow = waitedMs => Math.min(600, 100 + 25 * Math.floor(waitedMs / 1000));
function runRankedMatchmaking() {
  const t = now();
  for (const queue of Object.keys(RANKED)) {
    const size = RANKED[queue].size;
    let entries = rankedQueue.filter(e => e.queue === queue && players.get(e.pid) && players.get(e.pid).connected).sort((a, b) => a.mmr - b.mmr);
    // Developer profiles are wildcards: they take the next available opponents.
    for (const w of entries.filter(e => { const pl = players.get(e.pid); return pl && isAdmin(pl.profile); })) {
      if (!entries.includes(w) || entries.length < size) break;
      const group = [w, ...entries.filter(e => e !== w).slice(0, size - 1)];
      startRanked(queue, group); entries = entries.filter(e => !group.includes(e));
    }
    let made = true;
    while (made && entries.length >= size) {
      made = false;
      for (let i = 0; i + size <= entries.length; i++) {
        const group = entries.slice(i, i + size);
        const spread = group[size - 1].mmr - group[0].mmr;
        const window = Math.min(...group.map(e => rankWindow(t - e.since)));
        if (spread <= window) {
          startRanked(queue, group);
          entries = entries.filter(e => !group.includes(e));
          made = true;
          break;
        }
      }
    }
  }
}
function startRanked(queue, group) {
  for (const e of group) { const i = rankedQueue.indexOf(e); if (i >= 0) rankedQueue.splice(i, 1); }
  const cfg = RANKED[queue];
  const room = createRoom('ranked', { mode: cfg.mode, size: cfg.size, killTarget: cfg.kill, timeLimit: cfg.time, bots: false, ranked: queue });
  const ps = group.map(e => players.get(e.pid));
  if (queue === '2v2') {
    // Balance teams: sorted [a,b,c,d] -> (a+d) vs (b+c).
    const s = ps.slice().sort((x, y) => x.profile.ranked['2v2'].mmr - y.profile.ranked['2v2'].mmr);
    [s[0], s[3]].forEach(p => { p.team = 0; }); [s[1], s[2]].forEach(p => { p.team = 1; });
  }
  ps.forEach(p => { p.queue = null; uniqueName(p, room); addToRoom(p, room); });
  if (queue === '2v2') ps.forEach(p => { p.team = p.team || 0; });
  room.presetTeams = queue === '2v2';
  broadcast(room, { t: 'matched', kind: 'ranked', queue });
  startCountdown(room);
}
const ELO_K = 32;
function updateRatings(room, outcome) {
  // outcome: id -> 1 (win), 0.5 (draw), 0 (loss)
  const queue = room.ranked;
  const ps = room.rankedRoster.map(id => room.departed[id] || players.get(id)).filter(p => p && p.profile);
  const result = {};
  const teamOf = p => (queue === '2v2' ? p.team : p.id);
  for (const p of ps) {
    const r = p.profile.ranked[queue];
    const mates = ps.filter(o => teamOf(o) === teamOf(p));
    const foes = ps.filter(o => teamOf(o) !== teamOf(p));
    if (!foes.length) continue;
    // Standard Elo: E = 1 / (1 + 10^((Rb − Ra) / 400)), new = old + K × (S − E).
    // Teams use their average rating. K is 32 for everyone, so in 1v1 one player's gain is the other's loss.
    const avg = arr => arr.reduce((sum, o) => sum + eloRating(o.profile, queue), 0) / arr.length;
    const expected = 1 / (1 + Math.pow(10, (avg(foes) - avg(mates)) / 400));
    const s = outcome[p.id] !== undefined ? outcome[p.id] : 0;
    const k = ELO_K;
    const delta = isAdmin(p.profile) ? 0 : Math.round(k * (s - expected));
    result[p.id] = { before: r.mmr, delta, expected: Math.round(expected * 1000) / 1000, k };
  }
  for (const p of ps) {
    if (!result[p.id]) continue;
    const r = p.profile.ranked[queue];
    const oldRank = rankOf(r).label;
    r.mmr = Math.max(0, r.mmr + result[p.id].delta);
    applyAdmin(p.profile);
    r.games++;
    const s = outcome[p.id] !== undefined ? outcome[p.id] : 0;
    if (s === 1) { r.wins++; r.streak = Math.max(1, r.streak + 1); } else if (s === 0) { r.losses++; r.streak = Math.min(-1, r.streak - 1); } else { r.draws++; r.streak = 0; }
    r.peak = Math.max(r.peak, r.mmr);
    p.profile.stats.rankedMatches++;
    Object.assign(result[p.id], { after: r.mmr, rankBefore: oldRank, rankAfter: rankOf(r).label, outcome: s, games: r.games, wins: r.wins, losses: r.losses });
  }
  store.dirty();
  return result;
}

// ---------------------------------------------------------------------------
// Match flow
// ---------------------------------------------------------------------------
function canStartParty(room) {
  const hs = humans(room);
  if (room.phase !== 'lobby') return 'Match already running.';
  const needed = room.settings.bots ? 1 : MODES[room.settings.mode].min;
  if (hs.filter(p => p.connected).length < needed) return `Need at least ${needed} connected players${room.settings.bots ? '' : ' (or turn bots on)'}.`;
  const notReady = hs.filter(p => p.id !== room.host && (!p.ready || !p.connected));
  if (notReady.length) return `Waiting for ${notReady.map(p => p.name).join(', ')} to ready up.`;
  if (MODES[room.settings.mode].tag && hs.length + (room.settings.bots ? room.settings.size - hs.length : 0) < 2) return 'Tag needs at least 2 pilots.';
  return null;
}
function fillBots(room) {
  for (const id of room.order.slice()) { const o = players.get(id); if (o && o.bot) { room.order = room.order.filter(x => x !== id); players.delete(id); } }
  if (!room.settings.bots) return;
  while (room.order.length < room.settings.size) { const b = makeBot(room, room.settings.botDifficulty); addToRoom(b, room); }
}
function assignTeams(room) {
  const ms = members(room);
  if (!MODES[room.settings.mode].teams) { ms.forEach(p => { p.team = 0; }); return; }
  if (room.presetTeams) return;
  // Humans first, alternating, then bots fill the smaller team.
  const hs = ms.filter(p => !p.bot).sort(() => Math.random() - 0.5), bs = ms.filter(p => p.bot);
  const counts = [0, 0];
  for (const p of [...hs, ...bs]) { const t = counts[0] <= counts[1] ? 0 : 1; p.team = t; counts[t]++; }
}
function spawnPoint(room, p, initialIndex) {
  const pool = MODES[room.settings.mode].teams ? TEAM_SPAWNS[p.team] : SPAWNS;
  if (initialIndex !== undefined) return pool[initialIndex % pool.length].slice();
  const foes = members(room).filter(o => o !== p && o.alive && (!MODES[room.settings.mode].teams || o.team !== p.team));
  if (!foes.length) return pool[Math.floor(Math.random() * pool.length)].slice();
  // Clear of every opponent, but close enough to get back into the fight, and not always the same spot.
  const spots = pool.map(s => ({ s, d: Math.min(...foes.map(o => dist(o.pos, s))) })).sort((a, b) => a.d - b.d);
  const clear = spots.filter(o => o.d >= 55).slice(0, 4);
  return (clear.length ? clear[Math.floor(Math.random() * clear.length)] : spots[spots.length - 1]).s.slice();
}
// A duel starts on opposite sides at the same distance. Everyone else gets a random spot of their own.
function spawnOrder(n) {
  if (n === 2) return Math.random() < 0.5 ? [3, 4] : [4, 3];
  return SPAWNS.map((s, i) => i).sort(() => Math.random() - 0.5);
}
function startCountdown(room) {
  if (room.kind !== 'ranked') fillBots(room);
  assignTeams(room);
  room.phase = 'countdown';
  room.ended = false;
  room.startsAt = now() + COUNTDOWN_MS;
  const mode = MODES[room.settings.mode];
  room.endsAt = room.startsAt + (mode.tag ? mode.roundTime : room.settings.timeLimit) * 1000;
  room.teamScores = [0, 0];
  room.departed = {};
  room.rankedRoster = room.ranked ? humans(room).map(p => p.id) : null;
  room.matchHumans = humans(room).length;
  const ms = members(room);
  const used = [0, 0];
  const order = spawnOrder(ms.length);
  ms.forEach((p, i) => {
    p.score = 0; p.deaths = 0; p.humanKills = 0; p.hp = 100; p.alive = true; p.respawnAt = 0; p.stunUntil = 0;
    p.pos = mode.teams ? spawnPoint(room, p, used[p.team]++) : SPAWNS[order[i % order.length]].slice();
    if (!mode.teams && i >= SPAWNS.length) p.pos = [p.pos[0] + (i % 3) * 4 - 4, p.pos[1], p.pos[2] + 4];
    p.activeAt = room.startsAt; p.awayWarned = false; p.aim = null; p.fire = {}; p.parryAt = 0;
    p.vel = [0, 0, 0]; p.protectUntil = room.startsAt + SPAWN_PROTECT_MS; p.teleportUntil = room.startsAt + 1500;
    p.bucket = DPS_BUCKET; p.lastHitBy = null; p.rejected = 0; p.parryUntil = 0;
  });
  room.tag = mode.tag ? { its: new Set(), round: 1, rounds: mode.rounds, immune: new Map() } : null;
  if (room.tag) pickIts(room, false);
  assignBotAuth(room);
  broadcast(room, {
    t: 'match', phase: 'countdown', kind: room.kind, mode: room.settings.mode, map: room.settings.map, killTarget: room.settings.killTarget, timeLimit: room.settings.timeLimit,
    ranked: room.ranked, startsAt: room.startsAt, endsAt: room.endsAt, serverNow: now(), botAuth: room.botAuth, botDifficulty: room.settings.botDifficulty,
    spawns: Object.fromEntries(ms.map(p => [p.id, p.pos])), players: ms.map(p => publicPlayer(p, room)),
    tag: room.tag ? { its: [...room.tag.its], round: 1, rounds: room.tag.rounds } : null
  });
  sendRoom(room);
}
function pickIts(room, announce) {
  const ms = members(room).filter(p => p.connected || p.bot);
  if (!ms.length) return;
  const count = Math.max(1, Math.round(ms.length / 4));
  // Lowest scorers are more likely to start as IT (catch-up), ties random.
  const pool = ms.slice().sort((a, b) => a.score - b.score || Math.random() - 0.5);
  room.tag.its = new Set(pool.slice(0, Math.min(count, ms.length - 1 || 1)).map(p => p.id));
  if (announce) broadcast(room, { t: 'tagstate', its: [...room.tag.its], round: room.tag.round });
}
function endMatch(room, reason) {
  if (room.phase !== 'playing' && room.phase !== 'countdown') return;
  room.phase = 'results';
  room.resultsUntil = now() + RESULTS_MS;
  const ms = members(room);
  const mode = MODES[room.settings.mode];
  const standings = ms.map(p => ({ id: p.id, name: p.name, score: p.score, deaths: p.deaths, connected: p.connected, bot: p.bot, team: p.team, clanTag: clanTagOf(p) }))
    .sort((a, b) => b.score - a.score || a.deaths - b.deaths);
  let winner = null, winningTeam = null;
  if (mode.teams) {
    const [a, b] = room.teamScores;
    winningTeam = a === b ? null : a > b ? 0 : 1;
    if (reason === 'team-left') winningTeam = room.forfeitWinner;
  } else {
    const tie = standings.length > 1 && standings[0].score === standings[1].score && standings[0].deaths === standings[1].deaths;
    winner = tie ? null : standings[0] && standings[0].id;
    if (reason === 'team-left') winner = room.forfeitWinner;
  }
  const outcome = {};
  for (const p of ms.filter(o => !o.bot)) outcome[p.id] = mode.teams ? (winningTeam === null ? 0.5 : p.team === winningTeam ? 1 : 0) : (winner === null ? 0.5 : p.id === winner ? 1 : 0);
  // Ranked: players who left during the match count as losses.
  let rating = null;
  if (room.ranked) {
    for (const id of room.rankedRoster) if (!ms.find(p => p.id === id)) outcome[id] = 0;
    rating = updateRatings(room, outcome);
  }
  if (rating) for (const id of Object.keys(room.departed)) { const o = players.get(id); if (o) sendProfile(o); }
  const cv = awardContractValue(room, outcome);
  for (const p of ms.filter(o => !o.bot && o.profile)) {
    p.profile.stats.matches++; p.profile.stats.kills += p.score; p.profile.stats.deaths += p.deaths;
    if (outcome[p.id] === 1) p.profile.stats.wins++;
  }
  store.dirty();
  broadcast(room, { t: 'end', reason, mode: room.settings.mode, kind: room.kind, ranked: room.ranked, standings, winner, winningTeam, teamScores: room.teamScores, rating, cv, until: room.resultsUntil, serverNow: now() });
  for (const p of ms) sendProfile(p);
  sendRoom(room);
}
function awardContractValue(room, outcome) {
  const res = {};
  if (room.kind === 'party') return res;                         // private parties never earn CV
  if ((room.matchHumans || 0) < CV.minHumans) return res;          // needs real opponents
  const mult = room.kind === 'ranked' ? CV.rankedMultiplier : 1;
  const day = today();
  for (const p of humans(room)) {
    if (!p.profile || !p.connected && now() - p.dcAt > RECONNECT_GRACE_MS) continue;
    let amount = (CV.participation + p.humanKills * CV.humanKill + (outcome[p.id] === 1 ? CV.win : 0)) * mult;
    amount = Math.min(amount, CV.matchCap);
    const prof = p.profile;
    if (prof.cvDay.day !== day) prof.cvDay = { day, amount: 0 };
    amount = Math.max(0, Math.min(amount, CV.dailyCap - prof.cvDay.amount));
    if (!amount) { res[p.id] = { amount: 0, capped: true }; continue; }
    prof.cvDay.amount += amount;
    prof.cv += amount;
    const clan = prof.clan && store.data.clans[prof.clan];
    let clanInfo = null;
    if (clan) {
      const before = clanLevel(clan.cv);
      clan.cv += amount;
      clan.contrib[prof.id] = (clan.contrib[prof.id] || 0) + amount;
      clanLog(clan, `${p.name} earned ${amount} CV`);
      clanInfo = { tag: clan.tag, cv: clan.cv, level: clanLevel(clan.cv), leveledUp: clanLevel(clan.cv) > before };
    }
    res[p.id] = { amount, total: prof.cv, today: prof.cvDay.amount, clan: clanInfo };
  }
  return res;
}
function backToLobby(room) {
  if (room.kind !== 'party') {
    // Quick Play and Ranked rooms dissolve after the results.
    for (const p of humans(room)) { p.room = null; send(p, { t: 'closed', reason: 'match-over' }); }
    closeRoom(room);
    return;
  }
  for (const id of room.order.slice()) { const o = players.get(id); if (o && o.bot) { room.order = room.order.filter(x => x !== id); players.delete(id); } }
  room.phase = 'lobby'; room.startsAt = room.endsAt = 0; room.tag = null;
  humans(room).forEach(p => { p.ready = false; });
  sendRoom(room);
}
function kill(room, victim, killer, weapon) {
  victim.alive = false; victim.hp = 0; victim.deaths++; victim.respawnAt = now() + RESPAWN_MS;
  const mode = MODES[room.settings.mode];
  const real = killer && killer !== victim && (!mode.teams || killer.team !== victim.team);
  if (real) {
    killer.score++;
    if (!victim.bot && !killer.bot) killer.humanKills++;
    if (mode.teams) room.teamScores[killer.team]++;
    killer.hp = Math.min(100, killer.hp + 20);
  }
  broadcast(room, { t: 'kill', killer: real ? killer.id : null, victim: victim.id, w: weapon, vfx: real ? killer.loadout.vfx : 'default', pos: victim.pos, killerHp: real ? killer.hp : 0, respawnAt: victim.respawnAt, teamScores: room.teamScores });
  if (real && (mode.teams ? room.teamScores[killer.team] >= room.settings.killTarget : killer.score >= room.settings.killTarget)) endMatch(room, 'kill-target');
}
function respawn(room, p, pos) {
  p.alive = true; p.hp = 100; p.pos = pos || spawnPoint(room, p); p.vel = [0, 0, 0]; p.respawnAt = 0;
  p.protectUntil = now() + SPAWN_PROTECT_MS; p.teleportUntil = now() + 1500; p.lastHitBy = null;
  broadcast(room, { t: 'respawn', id: p.id, p: p.pos, hp: p.hp });
}
function checkPlayable(room) {
  if (room.phase !== 'playing' && room.phase !== 'countdown') return;
  const mode = MODES[room.settings.mode];
  if (room.ranked) {
    // A side with nobody left forfeits.
    const alive = activeHumans(room);
    if (room.ranked === '2v2') {
      const sides = new Set(alive.map(p => p.team));
      if (sides.size < 2) { room.forfeitWinner = sides.size ? [...sides][0] : null; endMatch(room, 'team-left'); }
    } else if (alive.length < 2) { room.forfeitWinner = alive[0] ? alive[0].id : null; endMatch(room, 'team-left'); }
    return;
  }
  const humansLeft = activeHumans(room).length;
  const total = humansLeft + members(room).filter(p => p.bot).length;
  if (humansLeft < 1 || total < mode.min) endMatch(room, 'not-enough-players');
}
// ---------------------------------------------------------------------------
// Anti-cheat
// 1. Build check: ranked needs an approved, unmodified game file (approved_builds.json).
// 2. Referee checks: fire rate, damage, aim direction, parry spam and speed. A modified game can
//    claim anything; impossible claims are refused and add strikes. Strikes fade, so lag is fine.
// 3. Too many strikes: removed from the match, and locked out of everything online for a while.
// AC_STRIKES=off keeps the refusals but never removes anyone (used by the protocol tests).
// ---------------------------------------------------------------------------
const AC_ON = process.env.AC_STRIKES !== 'off';
const AC_LIMIT = 10, AC_FADE = 0.25;                       // strikes to act on; strikes forgiven per second
const AC_LOCKS = [1440, 10080, 43200];                     // online lock in minutes: 1, 7, then 30 days, the same as the game shows
const APPROVED_BUILDS = new Set(String(process.env.REDLINER_BUILDS || '').split(',').map(x => x.trim()).filter(Boolean));
try { for (const h of JSON.parse(require('fs').readFileSync(require('path').join(__dirname, 'approved_builds.json'), 'utf8')).builds || []) APPROVED_BUILDS.add(String(h)); } catch (e) { /* no list: any build may play ranked */ }
// "latest" in approved_builds.json is the oldest game version allowed online.
let LATEST_GAME = '';
try { const v = JSON.parse(require('fs').readFileSync(require('path').join(__dirname, 'approved_builds.json'), 'utf8')).latest; if (typeof v === 'string' && /^\d+\.\d+\.\d+$/.test(v) && process.env.REDLINER_ANY_BUILD !== '1') LATEST_GAME = v; } catch (e) { /* no list: any version */ }
function versionOlder(have, need) {
  const a = String(have || '0').split('.').map(Number), b = need.split('.').map(Number);
  for (let i = 0; i < 3; i++) if ((a[i] || 0) !== (b[i] || 0)) return (a[i] || 0) < (b[i] || 0);
  return false;
}
const BUILD_CHECK = APPROVED_BUILDS.size > 0 && process.env.REDLINER_ANY_BUILD !== '1';
// Shots per trigger pull, seconds between pulls, magazine. Buckets allow a full magazine at once, for lag.
const FIRE = {
  ace: [1, 0.2, 3], phoenix: [9, 0.85, 2], siege: [8, 0.78, 2], revolt: [5, 0.54, 3], monarch: [1, 0.76, 1], redliner: [9, 0.26, 2], melee: [9, 0.26, 2],
  botmelee: [1, 0.6, 2], botgun: [1, 1.7, 2]
};
function strike(p, weight, why) {
  const t = now();
  p.acScore = Math.max(0, (p.acScore || 0) - (t - (p.acAt || t)) / 1000 * AC_FADE) + weight; p.acAt = t;
  p.acWhy = p.acWhy || {}; p.acWhy[why] = (p.acWhy[why] || 0) + weight;
  if (!AC_ON || p.acScore < AC_LIMIT || p.acOut) return false;
  p.acOut = true;
  const top = Object.entries(p.acWhy).sort((a, b) => b[1] - a[1])[0][0];
  let mins = 0, until = 0;
  if (p.profile) {
    const ac = p.profile.ac = p.profile.ac || { n: 0, until: 0 };
    mins = AC_LOCKS[Math.min(ac.n, AC_LOCKS.length - 1)]; ac.n++; until = ac.until = t + mins * 60000; ac.why = top; store.dirty();
  }
  console.log(`anti-cheat: removed ${p.name} (${p.profile ? p.profile.tag : 'no profile'}) for ${top}, offence ${p.profile ? p.profile.ac.n : 1}`);
  if (p.profile) sendProfile(p);
  send(p, { t: 'error', code: 'anticheat', until, msg: `Removed by anti-cheat (${top}).${until ? ` Online play is locked for ${lockLeft(until)}.` : ''}` });
  const conn = p.conn;
  setImmediate(() => { p.acScore = 0; p.acWhy = {}; p.acOut = false; leaveCurrent(p, 'silent'); if (conn) setTimeout(() => conn.kill(4001), 150); });
  return true;
}
function fireAllowed(p, w, t) {
  const f = FIRE[w]; if (!f) return true;
  const cap = f[0] * f[2] + Math.max(1, f[0] * 0.5), rate = f[0] / f[1] * 1.2;
  p.fire = p.fire || {};
  const b = p.fire[w] || (p.fire[w] = { n: cap, t });
  b.n = Math.min(cap, b.n + (t - b.t) / 1000 * rate); b.t = t;
  if (b.n < 1) return false;
  b.n -= 1; return true;
}
// Long shots should land roughly where the shooter is looking. One odd hit means nothing; most of twelve does.
function trackAim(p, target, w) {
  if (!['ace', 'monarch', 'revolt'].includes(w)) return;
  const d = [target.pos[0] - p.pos[0], target.pos[1] - p.pos[1], target.pos[2] - p.pos[2]], len = Math.hypot(...d);
  if (len < 25 || !finite(p.yaw)) return;
  const cp = Math.cos(p.pitch || 0), dot = (-Math.sin(p.yaw) * cp * d[0] + Math.sin(p.pitch || 0) * d[1] - Math.cos(p.yaw) * cp * d[2]) / len;
  const a = p.aim = p.aim || { n: 0, off: 0 };
  a.n++; if (dot < 0.6) a.off++;
  if (a.n >= 12) { if (a.off / a.n > 0.6) strike(p, 6, 'impossible aim'); a.n = 0; a.off = 0; }
}
function refill(p) { const t = now(); p.bucket = Math.min(DPS_BUCKET, p.bucket + (t - p.bucketAt) / 1000 * DPS_REFILL); p.bucketAt = t; }
function isParrying(target, t) { return t <= target.parryUntil; }

// ---------------------------------------------------------------------------
// Message handling
// ---------------------------------------------------------------------------
function handle(conn, state, m) {
  if (m.t === 'ping') { conn.send({ t: 'pong', c: m.c, s: now() }); return; }
  if (m.t === 'hello') return hello(conn, state, m);
  const p = state.player;
  if (!p) { conn.send({ t: 'error', code: 'no-hello', msg: 'Say hello first.' }); return; }
  const room = p.room ? rooms.get(p.room) : null;
  if (LOCKED_ACTIONS.has(m.t) && lockedUntil(p)) return sendLocked(p);
  switch (m.t) {
    case 'attest': {
      const h = crypto.createHash('sha256').update(`${p.nonce}|${m.build}|${p.id}`).digest('hex');
      p.verified = typeof m.build === 'string' && APPROVED_BUILDS.has(m.build) && m.h === h; return;
    }
    case 'name': if (room && room.phase !== 'lobby' && room.phase !== 'forming') return; p.name = p.baseName = cleanName(m.name); if (p.profile) { p.profile.name = p.name; store.dirty(); } if (room) { uniqueName(p, room); sendRoom(room); } send(p, { t: 'named', name: p.name }); return;
    case 'loadout': setLoadout(p, m.loadout); if (room && (room.phase === 'lobby' || room.phase === 'forming')) sendRoom(room); return;
    // ---- parties
    case 'create': {
      leaveCurrent(p, 'silent');
      const r = createRoom('party', { mode: 'ffa', size: 4, bots: false, map: 'tokyo' });
      addToRoom(p, r); sendRoom(r); return;
    }
    case 'join': {
      const c = String(m.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
      const r = [...rooms.values()].find(x => x.kind === 'party' && x.code === c);
      if (!r) return send(p, { t: 'error', code: 'no-room', msg: `No party with code ${c || '(empty)'}.` });
      if (r === room) return sendRoom(r);
      const res = joinParty(p, r);
      if (!res.ok) send(p, { t: 'error', code: res.code, msg: res.msg });
      return;
    }
    case 'leave': leaveCurrent(p); send(p, { t: 'left' }); return;
    case 'ready': if (!room || room.phase !== 'lobby') return; p.ready = !!m.ready; sendRoom(room); return;
    case 'settings': {
      if (!room || room.kind !== 'party' || room.host !== p.id || room.phase !== 'lobby') return;
      const s = m.settings || {}, st = room.settings;
      if (own(MODES, s.mode)) st.mode = s.mode;
      if (MAPS.includes(s.map)) st.map = s.map;
      if ([7, 10, 15, 20, 25, 30].includes(s.killTarget)) st.killTarget = s.killTarget;
      if ([180, 300, 480].includes(s.timeLimit)) st.timeLimit = s.timeLimit;
      if (Number.isInteger(s.size) && s.size >= 2 && s.size <= 10) st.size = Math.max(s.size, humans(room).length);
      if (typeof s.bots === 'boolean') st.bots = s.bots;
      if (['easy', 'normal', 'hard'].includes(s.botDifficulty)) st.botDifficulty = s.botDifficulty;
      humans(room).forEach(o => { if (o.id !== room.host) o.ready = false; });
      sendRoom(room); return;
    }
    case 'start': {
      if (!room || room.kind !== 'party') return;
      if (room.host !== p.id) return send(p, { t: 'error', code: 'not-host', msg: 'Only the party leader can start the match.' });
      const why = canStartParty(room);
      if (why) return send(p, { t: 'error', code: 'cant-start', msg: why });
      startCountdown(room); return;
    }
    // ---- quick play / ranked
    case 'quick': quickPlay(p, m.mode, !!m.bots); return;
    case 'ranked': joinRankedQueue(p, m.queue); return;
    case 'unqueue': leaveRankedQueue(p); return;
    // ---- gameplay
    case 'st': return onState(p, room, m);
    case 'bst': return onBotStates(p, room, m);
    case 'hit': return onHit(p, room, m);
    case 'tag': return onTag(p, room, m);
    case 'fx': return onFx(p, room, m);
    // ---- chat
    case 'chat-mode': p.chatMode = ['off', 'quick', 'typed'].includes(m.mode) ? m.mode : 'off'; chatStatus(p); return;
    case 'chat': return onChat(p, room, m);
    case 'chat-report': return onChatReport(p, m);
    case 'chat-mod': return onChatMod(p, m);
    // ---- clans
    case 'clan': return onClan(p, m);
    case 'profile': sendProfile(p); return;
    case 'leaderboard': return sendLeaderboard(p, m.kind);
    case 'course': return onCourse(p, m);
    default: return;
  }
}
function hello(conn, state, m) {
  if (state.player) return;
  if (LATEST_GAME && versionOlder(m.game, LATEST_GAME)) { conn.send({ t: 'error', code: 'outdated', latest: LATEST_GAME, msg: `Online needs Chromatic Edge ${LATEST_GAME} or newer.` }); return; }
  if ((m.proto | 0) < PROTOCOL) { conn.send({ t: 'error', code: 'outdated', msg: 'Your game is older than this server. Download the latest Chromatic Edge version.' }); return; }
  const oldId = typeof m.token === 'string' ? tokens.get(m.token) : null;
  const old = oldId && players.get(oldId);
  if (old && !old.bot) {
    // The server can take 25 s to notice a dead link. Whoever holds the token is the player, so hand the slot over at once.
    const dead = old.connected ? old.conn : null;
    old.nonce = rid(12); old.conn = conn; old.connected = true; old.dcAt = 0; state.player = old;
    if (dead && dead !== conn) { dead.send({ t: 'error', code: 'replaced', msg: 'You signed in from another window.' }); dead.kill(4000); }
    if (m.loadout) setLoadout(old, m.loadout);
    conn.send({ t: 'welcome', id: old.id, token: old.token, name: old.name, resumed: true, version: VERSION, nonce: old.nonce, serverNow: now() });
    sendProfile(old);
    const room = rooms.get(old.room);
    if (room) {
      notice(room, `${old.name} reconnected`, 'join', old.id);
      if (room.kind === 'party' && (!room.host || !players.get(room.host) || !players.get(room.host).connected)) room.host = old.id;
      if (!room.botAuth || !players.get(room.botAuth) || !players.get(room.botAuth).connected) assignBotAuth(room);
      sendRoom(room);
      if (room.phase === 'countdown' || room.phase === 'playing') {
        conn.send(matchResume(room, old));
        old.teleportUntil = now() + 1500;
      }
    }
    return;
  }
  const p = makePlayer(conn, m.name);
  if (typeof m.profileKey === 'string' && /^[a-f0-9]{32,64}$/.test(m.profileKey)) {
    const pid = profileId(m.profileKey);
    if (!store.data.profiles[pid] && m.backup) { const d = backupRead(m.backup); if (d) restoreFromBackup(pid, d); }
    p.profile = profileFor(m.profileKey);
    // One live session per profile: the newer connection wins.
    const prevId = byProfile.get(p.profile.id);
    const prev = prevId && players.get(prevId);
    // A game that connected by itself never pushes out one you are using somewhere else.
    if (m.auto && prev && prev !== p && prev.connected) { players.delete(p.id); tokens.delete(p.token); conn.send({ t: 'error', code: 'in-use', msg: 'Your pilot is online on another device.' }); return conn.kill(4000); }
    if (prev && prev !== p) { leaveCurrent(prev, 'silent'); if (prev.conn && prev.connected) { prev.conn.send({ t: 'error', code: 'replaced', msg: 'You signed in from another window.' }); prev.conn.kill(4000); } players.delete(prev.id); tokens.delete(prev.token); }
    byProfile.set(p.profile.id, p.id);
    p.profile.name = p.name; p.profile.lastSeen = now(); store.dirty();
  }
  if (m.loadout) setLoadout(p, m.loadout);
  p.nonce = rid(12);
  state.player = p;
  conn.send({ t: 'welcome', id: p.id, token: p.token, name: p.name, resumed: false, version: VERSION, nonce: p.nonce, serverNow: now(), modes: MODES, ranked: Object.keys(RANKED) });
  sendProfile(p);
  if (lockedUntil(p)) sendLocked(p);
}
function matchResume(room, p) {
  const ms = members(room);
  return {
    t: 'match', phase: room.phase, resume: true, kind: room.kind, mode: room.settings.mode, map: room.settings.map, killTarget: room.settings.killTarget, timeLimit: room.settings.timeLimit,
    ranked: room.ranked, startsAt: room.startsAt, endsAt: room.endsAt, serverNow: now(), botAuth: room.botAuth, botDifficulty: room.settings.botDifficulty,
    spawns: { [p.id]: p.pos }, players: ms.map(o => publicPlayer(o, room)), teamScores: room.teamScores,
    tag: room.tag ? { its: [...room.tag.its], round: room.tag.round, rounds: room.tag.rounds } : null,
    me: { hp: p.hp, alive: p.alive, score: p.score, deaths: p.deaths, respawnAt: p.respawnAt }
  };
}
// Prestige badges. Levels are earned offline, so the game reports its own prestige; the server only keeps it in range
// and checks that a badge frame matches the prestige it needs. A badge is a look and never affects matches or ratings.
const PRESTIGE_MAX = 10, BADGE_FRAMES = { 'frame-laurel': 2, 'frame-halo': 5, 'frame-inferno': 10 };
function cleanBadge(l) {
  const n = Number.isInteger(l.prestige) ? Math.max(0, Math.min(PRESTIGE_MAX, l.prestige)) : 0;
  const need = typeof l.frame === 'string' ? own(BADGE_FRAMES, l.frame) : undefined;
  return { prestige: n, frame: need !== undefined && n >= need ? l.frame : '' };
}
function setLoadout(p, l) {
  if (!l || typeof l !== 'object') return;
  const pack = isSupporter(p.profile), look = (id, none) => { const v = cleanId(id, none); return PACK_LOOKS.has(v) && !pack ? none : v; };
  p.loadout = { gun: GUNS.includes(l.gun) ? l.gun : 'ace', gunSkin: cleanId(l.gunSkin, ''), swordSkin: look(l.swordSkin, ''), vfx: look(l.vfx, 'default'), supporter: pack, title: typeof l.title === 'string' && titleAllowed(p, l.title) ? l.title : '', ...cleanBadge(l) };
  const b = p.loadout, prof = p.profile;
  if (prof && typeof l.rank === 'string') { const r = shownRank(prof, l.rank); if ((prof.showRank || '') !== r) { prof.showRank = r; store.dirty(); } }
  if (prof && ((prof.prestige || 0) !== b.prestige || (prof.frame || '') !== b.frame)) { prof.prestige = b.prestige; prof.frame = b.frame; store.dirty(); }
}
function acceptMovement(p, room, pos, vel, t) {
  const dt = Math.max(0.03, (t - (p.lastState || t)) / 1000);
  const moved = dist(pos, p.pos);
  if (room.phase === 'countdown' && t < room.startsAt && moved > 2 && t > p.teleportUntil) return false;
  if (t > p.teleportUntil && moved > MAX_SPEED * Math.min(dt, 0.5) + 10) return false;
  // The slack above is per message, so a changed game could go faster by sending more of them. This allowance only refills with time.
  if (t <= p.teleportUntil && moved > 140) return null;   // just respawned: a late message from the old place
  p.moveBank = Math.min(MOVE_BANK, (p.moveBank === undefined ? MOVE_BANK : p.moveBank) + MAX_SPEED * Math.max(0, t - (p.moveBankAt || t)) / 1000); p.moveBankAt = t;
  if (moved > p.moveBank) return null;
  p.moveBank -= moved;
  if (t <= p.teleportUntil && moved > 20) p.trail = [];
  p.trail = (p.trail || []).filter(h => t - h.t <= SEEN_MS); p.trail.push({ t, p: p.pos }); if (p.trail.length > 40) p.trail.shift();
  p.pos = pos; p.vel = vel;
  return true;
}
const SEEN_MS = 350;
function seenDist(attacker, target, t) {
  let d = dist(attacker.pos, target.pos);
  if (!attacker.bot) for (const h of target.trail || []) if (t - h.t <= SEEN_MS) d = Math.min(d, dist(attacker.pos, h.p));
  return d;
}
function fellIntoVoid(room, p, t) {
  if (p.pos[1] >= VOID_Y || room.phase !== 'playing') return;
  if (room.tag) { respawn(room, p); return; }
  const credit = p.lastHitBy && t - p.lastHitAt < 6000 ? players.get(p.lastHitBy) : null;
  kill(room, p, credit && credit.room === room.id ? credit : p, 'void');
}
function onState(p, room, m) {
  if (!room || room.phase !== 'playing' && room.phase !== 'countdown') return;
  const pos = vec(m.p), vel = vec(m.v);
  if (!pos || !vel || !finite(m.y) || !finite(m.pi)) return;
  const t = now();
  if (p.alive) {
    const moveOk = acceptMovement(p, room, pos, vel, t);
    if (moveOk === null) { if (t > p.teleportUntil) { p.rejected++; send(p, { t: 'correct', p: p.pos }); } p.lastState = t; return; }   // too far in total: put back, but no strike, since a bad connection can cause it
    if (!moveOk) { p.rejected++; send(p, { t: 'correct', p: p.pos }); p.lastState = t; if (room.phase === 'playing' && t - (p.moveStrikeAt || 0) > 500) { p.moveStrikeAt = t; strike(p, 0.8, 'speed or teleport'); } return; }
    fellIntoVoid(room, p, t);
  }
  if (Math.abs(m.y - p.yaw) > 0.002 || Math.abs(m.pi - p.pitch) > 0.002 || ((m.a | 0) & 0xffff) !== p.atk || dist(vel, [0, 0, 0]) > 3) { p.activeAt = t; p.awayWarned = false; }
  p.yaw = m.y; p.pitch = Math.max(-1.6, Math.min(1.6, m.pi));
  const flags = (m.f | 0) & 0xffff;
  if ((flags & 32) && !(p.flags & 32)) {   // parry stance began (the game allows one every 0.65 s, sooner after a success)
    if (t - (p.parryAt || 0) >= 450) { const rest = t - (p.parryAt || 0) - 2000, miss = Math.max(0, (p.parryMiss || 0) - (rest > 0 ? 1 + Math.floor(rest / 700) : 0)); p.parryUntil = t + PARRY_TIRED_MS[Math.min(miss, 4)]; p.parryMiss = Math.min(5, miss + 1); p.parryAt = t; } else strike(p, 0.5, 'parry spam');
  }
  p.flags = flags; p.atk = (m.a | 0) & 0xffff; p.lastState = t;
}
function onBotStates(p, room, m) {
  if (!room || room.botAuth !== p.id || !Array.isArray(m.b) || (room.phase !== 'playing' && room.phase !== 'countdown')) return;
  const t = now();
  room.botsAt = t;
  for (const row of m.b.slice(0, 10)) {
    if (!Array.isArray(row)) continue;
    const b = players.get(row[0]);
    if (!b || !b.bot || b.room !== room.id || !b.alive) continue;
    const pos = vec(row.slice(1, 4)), vel = vec(row.slice(4, 7));
    if (!pos || !vel) continue;
    if (!acceptMovement(b, room, pos, vel, t)) { b.lastState = t; continue; }
    b.yaw = finite(row[7]) ? row[7] : 0; b.pitch = finite(row[8]) ? row[8] : 0;
    const flags = (row[9] | 0) & 0xffff;
    if ((flags & 32) && !(b.flags & 32)) b.parryUntil = t + PARRY_WINDOW_MS;
    b.flags = flags; b.atk = (row[10] | 0) & 0xffff; b.lastState = t;
    fellIntoVoid(room, b, t);
  }
}
function attackerFor(p, room, from) {
  if (!from || from === p.id) return p;
  const b = players.get(from);
  return b && b.bot && b.room === room.id && room.botAuth === p.id ? b : null;
}
function onHit(p, room, m) {
  if (!room || room.phase !== 'playing') return;
  const attacker = attackerFor(p, room, m.from);
  const target = players.get(m.to);
  const w = own(WEAPONS, m.w) ? m.w : null;
  const amt = Number(m.amt);
  const mine = attacker === p;
  const reject = (why, weight = 0, label = why) => { p.rejected++; send(p, { t: 'reject', to: m.to, why }); if (weight && mine) strike(p, weight, label); };
  if (!attacker) return reject('attacker');
  if (!w || (WEAPONS[w].bot && !attacker.bot) || (!WEAPONS[w].bot && attacker.bot)) return reject('weapon');
  if (!target || target.room !== room.id || target === attacker) return reject('target');
  if (room.tag) return reject('tag');
  if (MODES[room.settings.mode].teams && target.team === attacker.team) return reject('team');
  if (!finite(amt) || amt <= 0) return reject('amount');
  if (mine && amt > WEAPONS[w].max * 1.7) return reject('amount', 3, 'altered damage');
  if (!attacker.alive || !target.alive) return reject('dead');
  const t = now();
  if (!fireAllowed(attacker, w, t)) return reject('firerate', 0.6, 'fire rate');
  if (t < attacker.stunUntil) return reject('stunned');
  if (t < target.protectUntil) return reject('protected');
  if (dist(attacker.pos, target.pos) > WEAPONS[w].range) return reject('range', dist(attacker.pos, target.pos) > WEAPONS[w].range * 1.5 + 30 ? 1.5 : 0, 'weapon range');
  if (mine) trackAim(p, target, w);
  // Parry: an active stance blocks the hit (and the rest of that volley) and staggers the attacker.
  if (WEAPONS[w].parry && (isParrying(target, t) || (target.parryGraceFrom === attacker.id && t < target.parryGraceUntil))) {
    if (target.parryGraceFrom !== attacker.id || t >= target.parryGraceUntil) {
      target.parryUntil = 0; target.parryAt = 0; target.parryMiss = 0; target.parryGraceFrom = attacker.id; target.parryGraceUntil = t + 150;
      attacker.stunUntil = t + 700;
      broadcast(room, { t: 'parried', by: target.id, from: attacker.id, w });
    }
    return;
  }
  const dmg = Math.min(WEAPONS[w].max, Math.round(amt));
  refill(attacker);
  if (attacker.bucket < dmg) return reject('rate');
  attacker.bucket -= dmg;
  attacker.protectUntil = 0;
  target.hp = Math.max(0, target.hp - dmg);
  target.lastHitBy = attacker.id; target.lastHitAt = t;
  broadcast(room, { t: 'hit', from: attacker.id, to: target.id, amt: dmg, hp: target.hp, w });
  if (target.hp <= 0) kill(room, target, attacker, w);
}
function onTag(p, room, m) {
  if (!room || !room.tag || room.phase !== 'playing') return;
  const tagger = attackerFor(p, room, m.from);
  const target = players.get(m.to);
  const t = now();
  if (!tagger || !target || target.room !== room.id || target === tagger) return;
  if (!room.tag.its.has(tagger.id) || room.tag.its.has(target.id)) return;
  if ((room.tag.immune.get(target.id) || 0) > t || t < tagger.stunUntil) return;
  if (seenDist(tagger, target, t) > 10) return send(p, { t: 'reject', to: m.to, why: 'range', d: Math.round(dist(tagger.pos, target.pos)), tp: tagger.pos.map(Math.round), xp: target.pos.map(Math.round) });
  if (isParrying(target, t)) {
    target.parryUntil = 0; target.parryAt = 0; target.parryMiss = 0; tagger.stunUntil = t + 1100;
    broadcast(room, { t: 'parried', by: target.id, from: tagger.id, w: 'tag' });
    return;
  }
  room.tag.its.delete(tagger.id); room.tag.its.add(target.id);
  room.tag.immune.set(tagger.id, t + 2500);
  tagger.score += 1;
  broadcast(room, { t: 'tagged', from: tagger.id, to: target.id, its: [...room.tag.its], scores: Object.fromEntries(members(room).map(o => [o.id, o.score])) });
}
function onFx(p, room, m) {
  if (!room || room.phase !== 'playing') return;
  const src = attackerFor(p, room, m.from);
  if (!src || !src.alive) return;
  const t = now();
  if (t - p.fxBudget.t > 1000) { p.fxBudget.t = t; p.fxBudget.n = 0; }
  if (++p.fxBudget.n > 60) return;
  const kind = ['beam', 'shell', 'slash'].includes(m.k) ? m.k : null;
  const a = vec(m.a), b = m.b ? vec(m.b) : null;
  if (!kind || !a || dist(a, src.pos) > 30) return;
  broadcast(room, { t: 'fx', from: src.id, k: kind, a, b, c: finite(m.c) ? m.c & 0xffffff : 0xff1e38, w: cleanId(m.w, 'ace'), s: cleanId(m.s, '') }, p.id);
}

// ---------------------------------------------------------------------------
// Chat and moderation
// Quick chat is a fixed list of phrases. Typed chat goes only to players who turned it on, is limited to
// match/party, team and clan, and every message is checked here, so a modified game can't skip the filter.
// Only reported messages are saved, and they are deleted after 30 days.
// ---------------------------------------------------------------------------
const CHAT_QUICK = 12;                                              // the phrases themselves are in the game
const CHAT_MAX = 120, CHAT_NEW_MS = process.env.CHAT_NEW_MS !== undefined ? Number(process.env.CHAT_NEW_MS) : 10 * 60000;   // new pilots wait before typing
const CHAT_MUTES = [5, 60, 1440];                                   // automatic mutes in minutes
const CHAT_CLEAN_MS = 7 * 864e5, REPORT_KEEP_MS = 30 * 864e5, REPORT_MAX = 200;
const chatLog = new Map();                                          // channel key -> recent messages, in memory only
let chatSerial = 0;
// The word lists are stored in ROT13 so nobody has to read them here. Add your own plain words with CHAT_BLOCKED_WORDS="word1,word2".
const rot13 = s => s.replace(/[a-z]/g, c => String.fromCharCode((c.charCodeAt(0) - 84) % 26 + 97));
const CHAT_ANYWHERE = rot13('shpx shx spx avttre avttn snttbg phag zbgures ovgpu juber cravf intvan qvyqb oybjwbo ergneq genaal xvxr wvmm').split(' ');                  // refused even inside a longer word
const CHAT_WHOLE = rot13('jnax cnxv cbea cbeauho fuvg ohyyfuvg fuvggl nff nffubyr nefr qvpx pbpx chffl onfgneq fyhg snt qlxr gjng obyybpxf cevpx cvff phz gvgf obbof pbba fcvp puvax tbbx jrgonpx xlf encr encvfg anmv uvgyre uragnv zvys nany ubeal qvpxurnq fgsh qhzonff wnpxnff avt avtf shpp cuhpx ovngpu fug pag ogpu').split(' ')
  .concat(String(process.env.CHAT_BLOCKED_WORDS || '').toLowerCase().split(',').map(x => x.replace(/[^a-z]/g, '')).filter(x => x.length > 1));
const CHAT_PHRASES = rot13('xvyy lbhefrys,xvyy hefrys,xvyy lbhe frys,ubcr lbh qvr,arpx lbhefrys,unat lbhefrys,raq lbhe yvsr,fvrt urvy,juvgr cbjre,tnf gur').split(',');
const chatRuns = w => w.replace(/(.)\1*/g, (m, c) => (m.length > 1 ? `${c}{${m.length},}` : `${c}+`));   // "coool" still matches "cool", "as" doesn't match "ass"
const CHAT_ANY_RE = new RegExp(CHAT_ANYWHERE.map(chatRuns).join('|'));
const CHAT_WHOLE_RE = new RegExp(`^(?:${CHAT_WHOLE.map(chatRuns).join('|')})(?:e?s|z|ed|er|ers|ing|in|y|face|head|hole|holes)?$`);
const CHAT_LEET = { 0: 'o', 1: 'i', 3: 'e', 4: 'a', 5: 's', 7: 't', 8: 'b', 9: 'g', '@': 'a', $: 's', '!': 'i', '|': 'i', '+': 't', '(': 'c' };
const CHAT_FINE = /^(?:scunthorpe|snigger(?:s|ed|ing)?|niger|spicy|pricky|dicky)$/;   // innocent words that would trip the list
function badWord(w) {
  if (CHAT_FINE.test(w)) return false;
  if (CHAT_ANY_RE.test(w) || CHAT_WHOLE_RE.test(w)) return true;
  if (!/[*#%&]/.test(w)) return false;                              // sh*t: the symbols stand for letters
  if (w.replace(/[^a-z]/g, '').length < 2 || !/^[a-z]/.test(w)) return false;
  const re = new RegExp(`^${w.replace(/[*#%&]/g, '[a-z]')}$`);
  return CHAT_ANYWHERE.some(x => re.test(x)) || CHAT_WHOLE.some(x => re.test(x));
}
function chatProfane(text) {
  const base = String(text).toLowerCase().normalize('NFKD').replace(/[\u0300-\u036f]/g, '');
  const plain = base.replace(/[^a-z]+/g, ' ').trim();
  if (CHAT_PHRASES.some(x => ` ${plain} `.includes(` ${x} `))) return true;
  for (const one of ['i', 'l']) {
    const words = base.split(/\s+/).map(w => (/[a-z]/.test(w) ? w.replace(/[0-9@$!|+(]/g, c => (c === '1' ? one : CHAT_LEET[c] || c)) : w));
    const tokens = [];
    for (const w of words) {
      const edge = w.replace(/^[^a-z]+|[^a-z*#%&]+$/g, ''); if (!edge) continue;
      if (badWord(edge)) return true;
      const parts = edge.split(/[^a-z*#%&]+/).filter(Boolean); if (parts.some(badWord)) return true;
      if (parts.length > 1 && CHAT_ANY_RE.test(parts.join(''))) return true;
      tokens.push(...parts);
    }
    // Letters spaced out, and a word cut in two.
    let run = '';
    for (const t of [...tokens, '..']) { if (t.length === 1) { run += t; continue; } if (run.length > 2 && badWord(run)) return true; run = ''; }
    for (let i = 1; i < tokens.length; i++) { const j = tokens[i - 1] + tokens[i]; if (tokens[i - 1].length < 5 && tokens[i].length < 5 && CHAT_ANYWHERE.some(x => new RegExp(`^${chatRuns(x)}s?$`).test(j))) return true; }
  }
  return false;
}
function chatPersonal(text) {
  const s = String(text).toLowerCase();
  if (/https?:|www\.|discord\.|[a-z0-9_-]\s*(?:\.|\(dot\)|\[dot\]|\sdot\s)\s*(?:com|net|org|gg|io|me|co|tv|xyz|link|app|info|ru|uk|us)\b/.test(s)) return true;
  if (/\S+\s*(?:@|\(at\)|\[at\])\s*[a-z0-9-]+\s*(?:\.|dot)/.test(s)) return true;
  if (/(?:\d[\s().+-]*){7,}/.test(s)) return true;                  // phone numbers
  if (/\b\d{1,5}\s+[a-z]+(?:\s+[a-z]+)?\s+(?:street|st|road|rd|avenue|ave|lane|ln|drive|dr|court|boulevard|blvd)\b/.test(s)) return true;
  if (/\b(?:snapchat|instagram|insta|whatsapp|telegram|discord|tiktok|facebook|onlyfans)\b|\b(?:my|your|ur|add|add me on|on) (?:snap|kik|ig|disc|dc)\b/.test(s)) return true;
  return /\b(?:how old (?:are|r) (?:you|u)|what(?:'?s| is) (?:your|ur) (?:real name|address|number|phone|school|age)|where (?:do|d) ?(?:you|u) live|asl|send (?:me )?(?:a )?(?:pics?|photos?|nudes?)|(?:my|your|ur) (?:phone|address|password))\b/.test(s);
}
const chatKeyOf = p => crypto.createHash('sha256').update(`chat|${p.profile ? p.profile.id : p.token}`).digest('hex').slice(0, 16);   // lets a game remember who it muted without showing their pilot ID
function chatState(p) { const c = p.profile && p.profile.chat; if (!c) return { until: 0, ban: false }; return { until: c.until > now() ? c.until : 0, ban: !!c.ban }; }
function chatStatus(p) { const s = chatState(p); send(p, { t: 'chat-status', mode: p.chatMode || 'off', until: s.until, ban: s.ban, typeAt: p.profile ? p.profile.created + CHAT_NEW_MS : 0, mod: isAdmin(p.profile), serverNow: now() }); }
const chatNo = (p, why) => send(p, { t: 'chat-no', why });
function chatMute(prof, mins, ban) {
  const c = prof.chat = prof.chat || { n: 0, until: 0, ban: false, at: 0 };
  if (ban !== undefined) c.ban = ban;
  c.until = mins ? now() + mins * 60000 : 0; c.at = now(); store.dirty();
  const s = players.get(byProfile.get(prof.id)); if (s) { sendProfile(s); chatStatus(s); }   // the signed backup carries the mute through a restart
}
function chatOffence(p, weight) {
  const t = now(), o = p.chatBad = p.chatBad || { n: 0, at: t };
  if (t - o.at > 600000) o.n = 0;
  o.n += weight; o.at = t;
  if (o.n < 3 || !p.profile) return false;
  o.n = 0;
  const c = p.profile.chat = p.profile.chat || { n: 0, until: 0, ban: false, at: 0 };
  if (t - c.at > CHAT_CLEAN_MS) c.n = 0;
  const mins = CHAT_MUTES[Math.min(c.n, CHAT_MUTES.length - 1)]; c.n++;
  chatMute(p.profile, mins);
  chatNo(p, `You are muted for ${mins < 60 ? `${mins} minutes` : mins < 1440 ? `${mins / 60} hour` : '1 day'}. Keep it friendly.`);
  return true;
}
// Who hears a message, and the key its history is kept under.
function chatChannel(p, room, ch) {
  if (ch === 'clan') {
    const c = p.profile && p.profile.clan && store.data.clans[p.profile.clan]; if (!c) return null;
    return { key: `clan|${c.id}`, to: c.members.map(pid => players.get(byProfile.get(pid))).filter(Boolean) };
  }
  if (!room) return null;
  if (ch === 'team') { if (!MODES[room.settings.mode].teams || !['countdown', 'playing', 'results'].includes(room.phase)) return null; return { key: `team|${room.id}|${p.team}`, to: humans(room).filter(o => o.team === p.team) }; }
  return ch === 'room' ? { key: `room|${room.id}`, to: humans(room) } : null;
}
function onChat(p, room, m) {
  const t = now(), quick = Number.isInteger(m.q), st = chatState(p);
  if (!p.chatMode || p.chatMode === 'off' || lockedUntil(p)) return;
  if (quick ? m.q < 0 || m.q >= CHAT_QUICK : typeof m.text !== 'string') return;
  if (st.ban) return chatNo(p, 'You are banned from chat.');
  if (st.until) return chatNo(p, `You are muted for another ${Math.max(1, Math.ceil((st.until - t) / 60000))} min.`);
  const c = chatChannel(p, room, m.ch); if (!c) return chatNo(p, 'Nobody can hear that channel right now.');
  // Spam limits: one message a second, five in ten seconds.
  p.chatAt = (p.chatAt || []).filter(x => t - x < 10000);
  if (p.chatAt.length >= 5 || t - (p.chatAt[p.chatAt.length - 1] || 0) < 900) {
    p.chatFlood = t - (p.chatFloodAt || 0) < 10000 ? (p.chatFlood || 0) + 1 : 1; p.chatFloodAt = t;
    if (p.chatFlood >= 8) { p.chatFlood = 0; if (chatOffence(p, 1)) return; }
    return chatNo(p, 'Slow down a little.');
  }
  let text = '';
  if (!quick) {
    if (p.chatMode !== 'typed') return chatNo(p, 'Typed chat is off. You can turn it on in Settings.');
    if (!p.profile) return chatNo(p, 'Typed chat needs a pilot profile.');
    const wait = p.profile.created + CHAT_NEW_MS - t;
    if (wait > 0) return chatNo(p, `New pilots can type in ${Math.ceil(wait / 60000)} min. Quick chat works now.`);
    text = m.text.slice(0, 400).replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff]/g, '').replace(/\s+/g, ' ').trim().slice(0, CHAT_MAX);
    if (!text) return;
    if (/[^\p{Script=Latin}\p{M}\p{Extended_Pictographic}\u200d\ufe0f\u2018\u2019\u201c\u201d\u2013\u2026\x20-\x7e]/u.test(text)) return chatNo(p, 'Chat only supports Latin letters for now.');
    p.chatAt.push(t);                                               // refused messages count towards the limit too
    if (chatProfane(text)) { if (!chatOffence(p, 1)) chatNo(p, 'Not sent: that language isn\'t allowed.'); return; }
    if (chatPersonal(text)) return chatNo(p, 'Not sent: keep links and personal details out of chat.');
    // The last few lines read together, so a word can't be spelled out one message at a time.
    p.chatTail = (p.chatTail || []).filter(x => t - x.at < 20000 && x.key === c.key);
    if (text.replace(/[^\p{L}]/gu, '').length <= 3 && chatProfane([...p.chatTail.map(x => x.text), text].join(' '))) { p.chatTail = []; if (!chatOffence(p, 1)) chatNo(p, 'Not sent: that language isn\'t allowed.'); return; }
    if (p.chatLast && p.chatLast.text === text.toLowerCase() && t - p.chatLast.at < 30000) return chatNo(p, 'You just said that.');
    p.chatLast = { text: text.toLowerCase(), at: t };
    p.chatTail.push({ text, at: t, key: c.key }); if (p.chatTail.length > 6) p.chatTail.shift();
    const letters = text.replace(/[^a-z]/gi, ''); if (letters.length >= 8 && letters.replace(/[^A-Z]/g, '').length / letters.length > 0.7) text = text.toLowerCase();
    text = text.replace(/(.)\1{4,}/gu, '$1$1$1$1');
  } else p.chatAt.push(t);
  p.activeAt = t;
  const msg = { t: 'chat', id: `c${++chatSerial}`, ch: m.ch, from: p.id, k: chatKeyOf(p), name: p.name, at: t, ...(quick ? { q: m.q } : { text }) };
  const heard = c.to.filter(o => o.connected && (quick ? o.chatMode === 'quick' || o.chatMode === 'typed' : o.chatMode === 'typed'));
  if (!quick) {
    const log = chatLog.get(c.key) || { list: [] }; chatLog.set(c.key, log); log.at = t;
    log.list.push({ id: msg.id, at: t, pid: p.profile.id, tag: p.profile.tag, name: p.name, text, heard: heard.map(o => o.id) });
    if (log.list.length > 40) log.list.shift();
  }
  heard.forEach(o => send(o, msg));
  if (!quick && heard.length === 1) chatNo(p, 'Nobody else here has typed chat on.');
}
const CHAT_REASONS = ['abuse', 'spam', 'personal', 'other'];
function onChatReport(p, m) {
  if (!p.profile) return;
  const t = now(); p.reportAt = (p.reportAt || []).filter(x => t - x < 600000);
  if (p.reportAt.length >= 5) return chatNo(p, 'You have sent several reports. Try again in a few minutes.');
  let log = null, i = -1;
  for (const l of chatLog.values()) { i = l.list.findIndex(x => x.id === m.id); if (i >= 0) { log = l; break; } }
  const line = log && log.list[i];
  if (!line || !line.heard.includes(p.id)) return chatNo(p, 'That message is too old to report.');   // only messages you were sent
  if (line.pid === p.profile.id) return;
  p.reportAt.push(t);
  const list = store.data.reports, old = list.find(r => r.id === line.id && r.tag === line.tag && r.msgAt === line.at);
  if (old) { if (!old.by.includes(p.profile.tag)) { old.by.push(p.profile.tag); store.dirty(); } } else {
    list.unshift({ id: line.id, msgAt: line.at, at: t, tag: line.tag, pid: line.pid, name: line.name, text: line.text, why: CHAT_REASONS.includes(m.why) ? m.why : 'other', by: [p.profile.tag],
      around: log.list.slice(Math.max(0, i - 6), i + 3).map(x => ({ name: x.name, text: x.text, me: x === line })) });
    if (list.length > REPORT_MAX) list.length = REPORT_MAX;
    store.dirty();
    for (const o of players.values()) if (!o.bot && o.connected && isAdmin(o.profile) && o !== p) send(o, { t: 'notice', kind: 'warn', msg: 'A new chat report is waiting.' });
  }
  send(p, { t: 'notice', kind: 'join', msg: 'Report sent. Thank you.' });
}
function reportsFresh() { const d = store.data, n = d.reports.length; d.reports = d.reports.filter(r => now() - r.at < REPORT_KEEP_MS); if (d.reports.length !== n) store.dirty(); return d.reports; }
function onChatMod(p, m) {
  if (!isAdmin(p.profile)) return;                                  // developer pilot IDs only
  const prof = typeof m.tag === 'string' ? Object.values(store.data.profiles).find(x => x.tag === m.tag.toUpperCase()) : null;
  if (['mute', 'ban', 'lift'].includes(m.op)) {
    if (!prof) return chatNo(p, 'No pilot with that ID.');
    if (isAdmin(prof)) return chatNo(p, 'Developers can\'t be muted here.');
    if (m.op === 'mute') chatMute(prof, [60, 1440, 10080].includes(m.mins) ? m.mins : 60, false);
    else chatMute(prof, 0, m.op === 'ban');
    console.log(`chat: ${p.profile.tag} used ${m.op} on ${prof.tag}`);
  }
  if (m.op === 'clear' || ((m.op === 'mute' || m.op === 'ban') && m.id)) { store.data.reports = store.data.reports.filter(r => !(r.id === m.id && r.at === m.at)); store.dirty(); }
  const muted = Object.values(store.data.profiles).filter(x => x.chat && (x.chat.ban || x.chat.until > now())).slice(0, 100).map(x => ({ tag: x.tag, name: x.name, ban: !!x.chat.ban, until: x.chat.until }));
  send(p, { t: 'chat-mod', reports: reportsFresh().slice(0, 50).map(r => ({ id: r.id, at: r.at, tag: r.tag, name: r.name, text: r.text, why: r.why, by: r.by.length, around: r.around })), total: store.data.reports.length, muted, saved: !!process.env.DATA_DIR });
}
let chatSweepAt = 0;
function chatSweep(t) { if (t - chatSweepAt < 60000) return; chatSweepAt = t; for (const [k, l] of chatLog) if (t - l.at > 30 * 60000) chatLog.delete(k); reportsFresh(); }

// ---------------------------------------------------------------------------
// Clans
// ---------------------------------------------------------------------------
function clanSummary(c, viewerPid) {
  const level = clanLevel(c.cv);
  const ranked = Object.values(store.data.clans).sort((a, b) => b.cv - a.cv || a.created - b.created);
  return {
    id: c.id, name: c.name, tag: c.tag, description: c.description, open: c.open, cv: c.cv, level, maxLevel: CLAN_LEVEL_MAX, nextLevelAt: clanNext(level), rank: ranked.indexOf(c) + 1, clansTotal: ranked.length,
    created: c.created, role: viewerPid ? (c.roles[viewerPid] || 'member') : undefined,
    members: c.members.map(pid => { const pr = store.data.profiles[pid] || {}; return { pid, tag: pr.tag, name: pr.name || '?', role: c.roles[pid] || 'member', cv: c.contrib[pid] || 0, rank: pr.ranked ? wornRank(pr) : '', online: byProfile.has(pid) && players.get(byProfile.get(pid)) && players.get(byProfile.get(pid)).connected }; })
      .sort((a, b) => b.cv - a.cv),
    log: c.log.slice(0, 15)
  };
}
function clanBroadcast(c) {
  for (const pid of c.members) { const sid = byProfile.get(pid); const p = sid && players.get(sid); if (p) sendProfile(p); }
}
function clanLog(c, msg) { c.log.unshift({ at: now(), msg }); c.log.length = Math.min(c.log.length, 30); }
const ROLE_RANK = { member: 0, officer: 1, leader: 2 };
function onClan(p, m) {
  const prof = p.profile;
  if (!prof) return send(p, { t: 'error', code: 'no-profile', msg: 'Clans need a profile.' });
  const err = msg => send(p, { t: 'error', code: 'clan', msg });
  const clans = store.data.clans;
  const mine = prof.clan && clans[prof.clan];
  const role = mine ? (mine.roles[prof.id] || 'member') : null;
  switch (m.op) {
    case 'create': {
      if (mine) return err('Leave your current clan first.');
      const name = String(m.name || '').replace(/[^A-Za-z0-9 _\-']/g, '').replace(/\s+/g, ' ').trim().slice(0, 20);
      const tag = String(m.tag || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 4);
      if (chatProfane(name) || chatProfane(tag) || chatProfane(m.description || '') || chatPersonal(m.description || '')) return err('Please pick a friendlier clan name, tag and description.');
      if (name.length < 3) return err('Clan names need 3–20 characters.');
      if (tag.length < 2) return err('Clan tags need 2–4 letters or numbers.');
      if (Object.values(clans).some(c => c.name.toLowerCase() === name.toLowerCase())) return err('That clan name is taken.');
      if (Object.values(clans).some(c => c.tag === tag)) return err('That clan tag is taken.');
      const id = code(8, x => !!clans[x]);
      clans[id] = { id, name, tag, description: String(m.description || '').slice(0, 140), open: !!m.open, created: now(), cv: 0, members: [prof.id], roles: { [prof.id]: 'leader' }, contrib: {}, invited: [], log: [{ at: now(), msg: `${p.name} founded ${name}` }] };
      prof.clan = id; prof.invites = [];
      store.dirty(); sendProfile(p); return;
    }
    case 'invite': {
      if (!mine || ROLE_RANK[role] < 1) return err('Only clan leaders and officers can invite.');
      const tag = String(m.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
      const target = Object.values(store.data.profiles).find(x => x.tag === tag);
      if (!target) return err(`No pilot with ID ${tag || '(empty)'}.`);
      if (target.clan === mine.id) return err('They are already in your clan.');
      if (mine.members.length >= CLAN_MAX) return err(`Clans are limited to ${CLAN_MAX} members.`);
      if (target.invites.includes(mine.id)) return err('They already have an invite from your clan.');
      if (target.invites.length >= 20) return err('That pilot has too many open invites.');
      target.invites.push(mine.id);
      if (!mine.invited.includes(target.id)) mine.invited.push(target.id);
      clanLog(mine, `${p.name} invited ${target.name || target.tag}`);
      store.dirty();
      const sid = byProfile.get(target.id); const tp = sid && players.get(sid);
      if (tp) { sendProfile(tp); send(tp, { t: 'notice', msg: `${p.name} invited you to [${mine.tag}] ${mine.name}`, kind: 'info' }); }
      send(p, { t: 'notice', msg: `Invite sent to ${target.name || target.tag}`, kind: 'join' });
      clanBroadcast(mine); return;
    }
    case 'accept': case 'join': {
      const c = own(clans, m.id);
      if (!c) return err('That clan no longer exists.');
      if (mine) return err('Leave your current clan first.');
      if (m.op === 'accept' && !prof.invites.includes(c.id)) return err('That invite has expired.');
      if (m.op === 'join' && !c.open && !prof.invites.includes(c.id)) return err('That clan is invite-only.');
      if (!prof.invites.includes(c.id) && c.kicked && own(c.kicked, prof.id) > now()) return err('You were removed from that clan. Ask for an invite, or try again tomorrow.');
      if (c.kicked) delete c.kicked[prof.id];
      if (c.members.length >= CLAN_MAX) return err('That clan is full.');
      c.members.push(prof.id); c.roles[prof.id] = 'member'; c.invited = c.invited.filter(x => x !== prof.id);
      prof.clan = c.id; prof.invites = prof.invites.filter(x => x !== c.id);
      clanLog(c, `${p.name} joined`);
      store.dirty(); clanBroadcast(c); return;
    }
    case 'decline': prof.invites = prof.invites.filter(x => x !== m.id); if (own(clans, m.id)) clans[m.id].invited = clans[m.id].invited.filter(x => x !== prof.id); store.dirty(); sendProfile(p); return;
    case 'leave': {
      if (!mine) return;
      removeClanMember(mine, prof.id, `${p.name} left`);
      sendProfile(p); return;
    }
    case 'kick': case 'promote': case 'demote': case 'transfer': {
      if (!mine) return;
      const target = m.pid;
      if (!mine.members.includes(target) || target === prof.id) return err('Pick another member.');
      const trole = mine.roles[target] || 'member';
      if (m.op === 'kick') { if (ROLE_RANK[role] <= ROLE_RANK[trole]) return err('You can only remove members ranked below you.'); mine.kicked = Object.fromEntries(Object.entries(mine.kicked || {}).filter(([, until]) => until > now()).slice(-49)); mine.kicked[target] = now() + 864e5; removeClanMember(mine, target, `${p.name} removed ${(store.data.profiles[target] || {}).name || 'a member'}`); }
      if (m.op === 'promote') { if (role !== 'leader') return err('Only the leader can promote.'); mine.roles[target] = 'officer'; }
      if (m.op === 'demote') { if (role !== 'leader') return err('Only the leader can demote.'); mine.roles[target] = 'member'; }
      if (m.op === 'transfer') { if (role !== 'leader') return err('Only the leader can hand over the clan.'); mine.roles[target] = 'leader'; mine.roles[prof.id] = 'officer'; clanLog(mine, `${p.name} handed leadership to ${(store.data.profiles[target] || {}).name}`); }
      store.dirty(); clanBroadcast(mine);
      const sid = byProfile.get(target); const tp = sid && players.get(sid); if (tp) sendProfile(tp);
      return;
    }
    case 'settings': {
      if (!mine || ROLE_RANK[role] < 1) return err('Only clan leaders and officers can change settings.');
      if (typeof m.open === 'boolean') mine.open = m.open;
      if (typeof m.description === 'string' && (chatProfane(m.description) || chatPersonal(m.description))) return err('That description isn\'t allowed.');
      if (typeof m.description === 'string') mine.description = m.description.slice(0, 140);
      store.dirty(); clanBroadcast(mine); return;
    }
    case 'disband': {
      if (!mine || role !== 'leader') return err('Only the leader can disband the clan.');
      const ms = mine.members.slice();
      for (const pid of ms) { const pr = store.data.profiles[pid]; if (pr) pr.clan = null; }
      for (const pr of Object.values(store.data.profiles)) pr.invites = pr.invites.filter(x => x !== mine.id);
      delete clans[mine.id];
      store.dirty();
      for (const pid of ms) { const sid = byProfile.get(pid); const tp = sid && players.get(sid); if (tp) sendProfile(tp); }
      return;
    }
    case 'view': {
      const c = own(clans, m.id);
      if (!c) return err('That clan no longer exists.');
      send(p, { t: 'clanview', clan: clanSummary(c) }); return;
    }
    case 'search': {
      const q = String(m.q || '').toLowerCase().slice(0, 20);
      const list = Object.values(clans).filter(c => !q || c.name.toLowerCase().includes(q) || c.tag.toLowerCase().includes(q)).sort((a, b) => b.cv - a.cv).slice(0, 25)
        .map(c => ({ id: c.id, name: c.name, tag: c.tag, open: c.open, members: c.members.length, cv: c.cv, level: clanLevel(c.cv) }));
      send(p, { t: 'clansearch', q, list }); return;
    }
    default: return;
  }
}
function removeClanMember(c, pid, msg) {
  c.members = c.members.filter(x => x !== pid);
  const wasLeader = c.roles[pid] === 'leader';
  delete c.roles[pid];
  const pr = store.data.profiles[pid]; if (pr) pr.clan = null;
  clanLog(c, msg);
  if (!c.members.length) { delete store.data.clans[c.id]; store.dirty(); return; }
  if (wasLeader) {
    const next = c.members.find(x => c.roles[x] === 'officer') || c.members.slice().sort((a, b) => (c.contrib[b] || 0) - (c.contrib[a] || 0))[0];
    c.roles[next] = 'leader';
  }
  store.dirty(); clanBroadcast(c);
}
function sendLeaderboard(p, kind) {
  if (kind === 'players') {
    const list = Object.values(store.data.profiles).map(applyAdmin).filter(x => x.ranked['1v1'].games + x.ranked['2v2'].games > 0)
      .map(x => ({ name: x.name || x.tag, tag: x.tag, rank: bestRank(x).label, mmr: Math.max(x.ranked['1v1'].mmr, x.ranked['2v2'].mmr), clanTag: x.clan && store.data.clans[x.clan] ? store.data.clans[x.clan].tag : '', prestige: x.prestige || 0, frame: x.frame || '', supporter: isSupporter(x) }))
      .sort((a, b) => b.mmr - a.mmr).slice(0, 50);
    send(p, { t: 'leaderboard', kind: 'players', list }); return;
  }
  const list = Object.values(store.data.clans).sort((a, b) => b.cv - a.cv || a.created - b.created).slice(0, 50)
    .map((c, i) => ({ rank: i + 1, id: c.id, name: c.name, tag: c.tag, cv: c.cv, level: clanLevel(c.cv), members: c.members.length }));
  send(p, { t: 'leaderboard', kind: 'clans', list });
}

// ---------------------------------------------------------------------------
// Daily speed course: one board for everyone. A run arrives with its gate times and its recorded path. The server
// checks that they agree with each other and with how fast a pilot can move; every game then checks the
// path against the real gates before it races the ghost.
// ---------------------------------------------------------------------------
const COURSE_GATES = 14, COURSE_KEEP = 200, COURSE_GHOSTS = 25, COURSE_SHOW = 25;
function courseToday() {
  const d = store.data; if (!d.course || d.course.day !== today()) { d.course = { day: today(), runs: {} }; store.dirty(); }
  return d.course;
}
function courseProblem(m) {
  if (m.day !== today()) return 'That run is not from today.';
  const ms = Math.round(Number(m.ms)), sp = m.sp;
  if (!(ms > 8000 && ms < 1200000)) return 'That time is not possible.';
  if (!Array.isArray(sp) || sp.length !== COURSE_GATES || !sp.every((v, i) => finite(v) && v > (i ? sp[i - 1] + 200 : 200)) || Math.abs(sp[COURSE_GATES - 1] - ms) > 60) return 'The gate times do not add up.';
  if (typeof m.g !== 'string' || m.g.length < 80 || m.g.length > 48000 || !/^[A-Za-z0-9+/]+=*$/.test(m.g)) return 'The run has no path.';
  const b = Buffer.from(m.g, 'base64'); if (b.length % 8) return 'The path is damaged.';
  const n = b.length / 8; if (Math.abs(n * 100 - ms) > 1500) return 'The path does not match the time.';
  let far = 0;
  for (let i = 1; i < n; i++) { const d = Math.hypot(...[0, 2, 4].map(k => b.readInt16LE(i * 8 + k) - b.readInt16LE(i * 8 - 8 + k))) / 10; if (d > 45) far++; }   // 450 a second
  return far > 12 ? 'The path jumps too often.' : '';   // falling off the map puts you back at a gate, so a few jumps are normal
}
function courseList(p) {
  const c = courseToday(), me = p.profile && p.profile.id, all = Object.entries(c.runs).sort((a, b) => a[1].ms - b[1].ms || a[1].at - b[1].at), place = all.findIndex(([pid]) => pid === me);
  const row = ([pid, r], i) => ({ place: i + 1, name: r.name, tag: r.tag, clanTag: r.clanTag || '', ms: r.ms, me: pid === me, ghost: !!r.g });
  send(p, { t: 'course', day: c.day, total: all.length, list: all.slice(0, COURSE_SHOW).map(row), mine: place >= COURSE_SHOW ? row(all[place], place) : null });
}
function onCourse(p, m) {
  if (!p.profile) return;
  const c = courseToday();
  if (m.op === 'submit') {
    const t = now(); if (t - (p.courseAt || 0) < 3000) return; p.courseAt = t;
    const why = courseProblem(m); if (why) return send(p, { t: 'course-refused', why });
    const ms = Math.round(Number(m.ms)), prev = c.runs[p.profile.id];
    if (!prev || ms < prev.ms) c.runs[p.profile.id] = { ms, sp: m.sp.map(Math.round), g: m.g, name: p.baseName || p.name, tag: p.profile.tag, clanTag: clanTagOf(p), at: t };
    const order = Object.entries(c.runs).sort((a, b) => a[1].ms - b[1].ms);
    order.slice(COURSE_GHOSTS).forEach(([, r]) => { r.g = ''; }); order.slice(COURSE_KEEP).forEach(([pid]) => { delete c.runs[pid]; });
    store.dirty(); return courseList(p);
  }
  if (m.op === 'ghost') {
    const r = Object.values(c.runs).find(x => x.tag === m.tag);
    return send(p, r && r.g ? { t: 'course-ghost', day: c.day, name: r.name, tag: r.tag, ms: r.ms, sp: r.sp, g: r.g } : { t: 'course-refused', why: 'That ghost is not available any more.' });
  }
  courseList(p);
}

// ---------------------------------------------------------------------------
// Tick
// ---------------------------------------------------------------------------
let rankedTick = 0;
function tick() {
  const t = now();
  for (const p of [...players.values()]) {
    if (p.bot || p.connected) continue;
    const inQueue = p.queue || (p.room && rooms.get(p.room) && rooms.get(p.room).phase === 'forming');
    if (t - p.dcAt > (inQueue ? QUEUE_GRACE_MS : RECONNECT_GRACE_MS)) {
      const room = p.room && rooms.get(p.room);
      leaveCurrent(p, 'timeout');
      players.delete(p.id); tokens.delete(p.token);
      if (p.profile && byProfile.get(p.profile.id) === p.id) byProfile.delete(p.profile.id);
    }
  }
  chatSweep(t);
  if (++rankedTick % 20 === 0) runRankedMatchmaking();
  for (const room of [...rooms.values()]) {
    try { tickRoom(room, t); } catch (e) { console.error(`room ${room.id} failed and was closed:`, e); failRoom(room); }
  }
}
function failRoom(room) {
  for (const p of humans(room)) { p.room = null; send(p, { t: 'closed', reason: 'error' }); send(p, { t: 'notice', kind: 'error', msg: 'The server had a problem with this match and closed it.' }); }
  closeRoom(room);
}
function tickRoom(room, t) {
    const ms = members(room);
    if (room.phase === 'forming') {
      const hs = humans(room).filter(p => p.connected);
      const mode = MODES[room.settings.mode];
      if (hs.length >= room.settings.size) startCountdown(room);
      else if (room.settings.bots && hs.length >= 1 && t >= room.botFillAt) startCountdown(room);
      else if (!room.settings.bots && hs.length >= mode.min && t - room.formingSince >= QP_RELAX_MS) { room.settings.size = hs.length; startCountdown(room); }
      return;
    }
    if (room.phase === 'lobby') return;
    if (room.phase === 'results') { if (t >= room.resultsUntil) backToLobby(room); return; }
    if (room.phase === 'countdown' && t >= room.startsAt) { room.phase = 'playing'; room.botsAt = t; broadcast(room, { t: 'go', serverNow: t, endsAt: room.endsAt }); }
    if (room.phase === 'playing') {
      for (const p of ms) if (!p.alive && p.respawnAt && t >= p.respawnAt) respawn(room, p);
      if (room.kind !== 'party') for (const p of ms) if (!p.bot && p.connected) checkAway(p, t);
      if (room.phase !== 'playing') return;
      if (t >= room.endsAt) {
        if (room.tag) tagRoundOver(room);
        else { endMatch(room, 'time'); return; }
      }
      checkPlayable(room);
      if (room.phase !== 'playing') return;
      wakeBots(room, t);
    }
    if (room.phase === 'playing' || room.phase === 'countdown') {
      const its = room.tag ? room.tag.its : null;
      broadcast(room, {
        t: 's', n: t, left: Math.max(0, room.endsAt - t), ts: room.teamScores,
        ps: ms.map(p => [p.id, +p.pos[0].toFixed(2), +p.pos[1].toFixed(2), +p.pos[2].toFixed(2), +p.vel[0].toFixed(1), +p.vel[1].toFixed(1), +p.vel[2].toFixed(1),
          +p.yaw.toFixed(3), +p.pitch.toFixed(3), p.flags, p.atk, p.hp, p.alive ? 1 : 0, p.connected ? 1 : 0, p.score, p.deaths, its && its.has(p.id) ? 1 : 0])
      }, null, true);
    }
}
// Someone who has walked away is a free kill for one side and a missing player for the other.
const AWAY_WARN_MS = Number(process.env.AWAY_WARN_MS) || 45000, AWAY_KICK_MS = Number(process.env.AWAY_KICK_MS) || 70000;
function checkAway(p, t) {
  const idle = t - (p.activeAt || t);
  if (idle > AWAY_KICK_MS) { send(p, { t: 'notice', kind: 'warn', msg: 'You were removed from the match for being away.' }); leaveCurrent(p); send(p, { t: 'closed', reason: 'away' }); return; }
  if (idle > AWAY_WARN_MS && !p.awayWarned) { p.awayWarned = true; send(p, { t: 'notice', kind: 'warn', msg: 'Still there? Move, or you will be removed from the match.' }); }
}
function tagRoundOver(room) {
  const tag = room.tag;
  for (const p of members(room)) if (!tag.its.has(p.id)) p.score += 3;
  if (tag.round >= tag.rounds) { endMatch(room, 'rounds'); return; }
  tag.round++;
  tag.immune.clear();
  room.endsAt = now() + MODES.tag.roundTime * 1000;
  pickIts(room, false);
  const order = spawnOrder(room.order.length);
  members(room).forEach((p, i) => { p.alive = true; p.hp = 100; p.pos = SPAWNS[order[i % order.length]].slice(); p.vel = [0, 0, 0]; p.teleportUntil = now() + 1500; });
  broadcast(room, { t: 'round', round: tag.round, rounds: tag.rounds, its: [...tag.its], endsAt: room.endsAt, serverNow: now(),
    spawns: Object.fromEntries(members(room).map(p => [p.id, p.pos])), scores: Object.fromEntries(members(room).map(p => [p.id, p.score])) });
}
function onDisconnect(p) {
  p.connected = false; p.dcAt = now();
  const room = rooms.get(p.room);
  if (room) {
    p.ready = false;
    const grace = room.phase === 'forming' ? QUEUE_GRACE_MS : RECONNECT_GRACE_MS;
    notice(room, `${p.name} disconnected · holding their slot for ${Math.round(grace / 1000)}s`, 'warn');
    if (room.host === p.id) migrateHost(room);
    if (room.botAuth === p.id) assignBotAuth(room);
    sendRoom(room);
  }
}
// The host is about to stop this server (a new deploy, or going to sleep): save, hand out fresh backups and say so.
function shutdown() {
  for (const p of players.values()) if (!p.bot && p.connected) { if (p.profile) sendProfile(p); send(p, { t: 'notice', kind: 'warn', msg: 'The server is restarting. You will be reconnected in a moment.' }); }
  store.flush();
}
function status() {
  return {
    name: 'redliner-mp', version: VERSION, protocol: PROTOCOL, latestGame: LATEST_GAME, pardoned: PARDONED, serverNow: now(), ok: true, rooms: rooms.size, players: [...players.values()].filter(p => !p.bot && p.connected).length,
    quickPlay: Object.fromEntries([...qpQueues.entries()].map(([k, list]) => [k, list.map(id => rooms.get(id)).filter(r => r && r.phase === 'forming').reduce((n, r) => n + humans(r).length, 0)])),
    rankedQueue: { '1v1': rankedQueue.filter(e => e.queue === '1v1').length, '2v2': rankedQueue.filter(e => e.queue === '2v2').length },
    persistence: { ...store.describe(), backups: BACKUP_SIGNING }, antiCheat: { strikes: AC_ON, buildCheck: BUILD_CHECK, approvedBuilds: APPROVED_BUILDS.size }
  };
}
// What friends may see of each other, and how a message reaches one of them.
const session = pid => { const p = players.get(byProfile.get(pid)); return p && p.connected ? p : null; };
const social = {
  byTag(tag) { const x = Object.values(store.data.profiles).find(q => q.tag === tag); return x ? x.id : ''; },
  look(pid) {
    const x = store.data.profiles[pid], p = session(pid), room = p && p.room && rooms.get(p.room);
    return { online: !!p, at: !room ? '' : room.kind === 'party' && room.phase === 'lobby' ? 'party' : room.phase === 'forming' ? 'queue' : 'match', tag: x ? x.tag : '', name: x ? x.name : '', rank: x ? wornRank(applyAdmin(x)) : '', title: p && p.loadout.title || '' };
  },
  tell(pid, m) { const p = session(pid); if (!p) return false; send(p, m); return true; },
  party(pid) { const p = session(pid), room = p && p.room && rooms.get(p.room); return room && room.kind === 'party' && room.phase === 'lobby' ? { code: room.code, name: p.name } : null; }
};
module.exports = { handle, tick, onDisconnect, status, shutdown, TICK_MS, VERSION, players, rooms, rankOf, clanLevel, approveBuild: h => APPROVED_BUILDS.add(h), supporters, social, _backup: { backupFor, backupRead, restoreFromBackup, profileId, store }, _test: { chatProfane, chatPersonal, updateRatings, profilePayload, titleAllowed, isAdmin, peakTier, players } };
