'use strict';
// REDLINER multiplayer server v2 — network layer.
// Zero dependencies: the WebSocket protocol (RFC 6455) runs on Node's built-in
// http/crypto modules, so `node server.js` is all Render needs.
const http = require('http');
const crypto = require('crypto');
const core = require('./server_core');
const game = require('./game').create(core.approveBuild);
const accounts = require('./accounts').create(core);
const PORT = Number(process.env.PORT) || 8787;
const IDLE_TIMEOUT_MS = 25000;
const MAX_FRAME = 64 * 1024;
const MAX_CONNS = Number(process.env.MAX_CONNS) || 1200, MAX_PER_IP = Number(process.env.MAX_PER_IP) || 24;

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
        if (total > MAX_FRAME || this.frags.length > 64) return this.kill(1009);
        if (!fin) continue;
        const msg = Buffer.concat(this.frags).toString('utf8');
        this.frags = [];
        if (op === 0x2) continue;                 // binary not used
        // Flood guard: at most 120 messages per second per socket.
        const now = Date.now();
        if (now - this.rate.t > 1000) { this.rate.t = now; this.rate.n = 0; }
        if (++this.rate.n > 120) continue;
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
  send(obj, droppable = false) { this.sendText(JSON.stringify(obj), droppable); }
  sendText(text, droppable = false) {
    if (!this.open) return;
    // Under backpressure, skip snapshots (the next one supersedes them) but never events.
    if (droppable && this.socket.writableLength > 512 * 1024) return;
    this.sendFrame(0x1, Buffer.from(text));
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


const conns = new Set();
setInterval(() => { try { core.tick(); } catch (e) { console.error('tick error', e); } }, core.TICK_MS);
setInterval(() => {
  const t = Date.now();
  for (const c of conns) { if (t - c.lastSeen > IDLE_TIMEOUT_MS) c.kill(1001); else c.ping(); }
}, 8000);
const server = http.createServer((req, res) => {
  if (/^\/game(?:[/?]|$)/.test(String(req.url)) && (req.method === 'GET' || req.method === 'HEAD')) return game.handle(req, res);
  if (/^\/kofi\/?(?:\?|$)/.test(String(req.url)) && req.method === 'POST') return accounts.kofi(req, res);
  res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*', 'Access-Control-Expose-Headers': 'Date', 'Cache-Control': 'no-store' });
  res.end(JSON.stringify({ ...core.status(), accounts: accounts.describe(), supporterPack: accounts.shop(), game: game.describe() }));
});
// Render puts the player's address first in x-forwarded-for.
const ipOf = (req, socket) => String(req.headers['x-forwarded-for'] || socket.remoteAddress || '').split(',')[0].trim();
server.on('upgrade', (req, socket) => {
  socket.on('error', () => { /* the player closed the tab mid-handshake */ });
  const ip = ipOf(req, socket);
  let same = 0; for (const c of conns) if (c.ip === ip) same++;
  if (conns.size >= MAX_CONNS || same >= MAX_PER_IP) { socket.end('HTTP/1.1 503 Service Unavailable\r\n\r\n'); return; }
  const key = req.headers['sec-websocket-key'];
  if (!key || String(req.headers.upgrade).toLowerCase() !== 'websocket') { socket.end('HTTP/1.1 400 Bad Request\r\n\r\n'); return; }
  const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  socket.write(['HTTP/1.1 101 Switching Protocols', 'Upgrade: websocket', 'Connection: Upgrade', `Sec-WebSocket-Accept: ${accept}`, '', ''].join('\r\n'));
  const conn = new Conn(socket); conn.ip = ip;
  const state = { player: null };
  conns.add(conn);
  conn.onmessage = m => (m.t === 'acct' ? accounts.message(conn, m) : core.handle(conn, state, m));
  conn.onclose = () => {
    conns.delete(conn);
    const p = state.player;
    if (p && p.conn === conn) core.onDisconnect(p);
  };
});
// Render sends SIGTERM before a deploy or a restart.
let stopping = false;
function stop() {
  if (stopping) return; stopping = true;
  try { core.shutdown(); } catch (e) { console.error('shutdown error', e); }
  setTimeout(() => { for (const c of conns) c.kill(1012); process.exit(0); }, 400);
}
process.on('SIGTERM', stop);
process.on('SIGINT', stop);
server.listen(PORT, () => console.log(`REDLINER multiplayer server ${core.VERSION} listening on :${PORT}`));
module.exports = { server };
