'use strict';
// Game updates. Put a new version next to this file, or in a folder named "game", and deploy: players' games find it, download it and
// switch to it by themselves.
//
//   CHROMATIC_EDGE_v1.54.0.update.html         the small update file (no songs, under 1 MB), in either place, or
//   game/CHROMATIC_EDGE_v1.54.0.html           the full public game file; the songs are split off here (only in "game")
//
// The highest version found is the one offered, so older files can stay or go. Its build is approved
// for ranked automatically. Never put the private SOURCE file on the server.
//
//   GET /game          { version, hash, size, parts }     parts: fingerprints of the songs the page needs
//   GET /game/<hash>   the page, or one of its songs
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');
const sha = t => crypto.createHash('sha256').update(t).digest('hex');
const newer = (a, b) => { const x = a.split('.').map(Number), y = b.split('.').map(Number); for (let i = 0; i < 3; i++) if (x[i] !== y[i]) return x[i] > y[i]; return false; };
const versionIn = text => (/id="version-label">VERSION v(\d+\.\d+\.\d+)</.exec(text) || [])[1] || '';

function create(approve, dir = path.join(__dirname, 'game'), beside = dir === path.join(__dirname, 'game') ? __dirname : '') {
  const files = new Map(); let info = null, note = '';
  let best = null; const list = (d, want) => { try { return d ? fs.readdirSync(d).filter(n => want.test(n)).map(n => path.join(d, n)) : []; } catch (e) { return []; } };
  const names = [...list(dir, /\.html$/i), ...list(beside, /\.update\.html$/i)];
  for (const file of names) {
    const name = path.basename(file);
    try {
      const text = fs.readFileSync(file, 'utf8').replace(/\r\n/g, '\n'), version = versionIn(text);
      if (!version || !text.includes('id="rl-core"') || !text.includes('window.ceVersion')) { note = `${name} is not a public game file that can update itself (v1.54 or newer)`; console.error('game update skipped:', note); continue; }
      if (!best || newer(version, best.version) || (version === best.version && text.length < best.text.length)) best = { name, text, version };
    } catch (e) { note = `${name}: ${e.message}`; console.error('game update skipped:', note); }
  }
  if (best) {
    const parts = [], put = t => { const h = sha(t); files.set(h, zlib.gzipSync(t, { level: 9 })); return h; };
    const page = best.text.replace(/(<script type="application\/octet-stream" id="ce-song-\d+" data-h=")([a-f0-9]{64})(">)([^<]*)(<\/script>)/g, (all, a, h, b, body, z) => {
      if (body !== `%%CE:${h}%%`) h = put(body); parts.push(h); return `${a}${h}${b}%%CE:${h}%%${z}`;
    });
    const at = page.indexOf('id="rl-core"'), build = (/="([a-f0-9]{64})"/.exec(page.slice(page.indexOf('</script>', at))) || [])[1];
    if (build) approve(build);
    info = { version: best.version, hash: put(page), size: Buffer.byteLength(page), parts };
    console.log(`Offering game update v${info.version} (${best.name})`);
  }
  const head = { 'Access-Control-Allow-Origin': '*' };
  // Answers GET /game and GET /game/<hash>.
  function handle(req, res) {
    const hash = String(req.url).split('?')[0].slice(6).replace(/\/$/, '');
    if (!hash) { res.writeHead(200, { ...head, 'Content-Type': 'application/json', 'Cache-Control': 'no-store' }); return res.end(JSON.stringify(info || { version: '' })); }
    const body = files.get(hash); if (!body) { res.writeHead(404, { ...head, 'Content-Type': 'text/plain', 'Cache-Control': 'no-store' }); return res.end('not found'); }
    const gzip = /\bgzip\b/.test(String(req.headers['accept-encoding'] || '')), out = gzip ? body : zlib.gunzipSync(body);
    res.writeHead(200, { ...head, 'Content-Type': 'text/plain; charset=utf-8', 'Cache-Control': 'public, max-age=31536000, immutable', Vary: 'Accept-Encoding', 'Content-Length': out.length, ...(gzip ? { 'Content-Encoding': 'gzip' } : {}) }); res.end(req.method === 'HEAD' ? undefined : out);
  }
  return { handle, describe: () => ({ version: info ? info.version : '', ...(note ? { note } : {}) }) };
}
module.exports = { create };
