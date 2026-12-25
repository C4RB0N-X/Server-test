'use strict';
// Persistent data (profiles, ranked ratings, clans, Contract Value).
// Stored as one JSON file, written atomically (temp file + rename) at most
// once every 2 s and on shutdown. Set DATA_DIR to a persistent disk path.
const fs = require('fs');
const path = require('path');

const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const FILE = path.join(DATA_DIR, 'redliner-data.json');
const data = { version: 1, profiles: {}, clans: {}, course: null, reports: [] };
let pending = null, lastSave = 0, loadError = '';

function load() {
  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    if (fs.existsSync(FILE)) {
      const parsed = JSON.parse(fs.readFileSync(FILE, 'utf8'));
      if (parsed && typeof parsed === 'object') {
        data.profiles = parsed.profiles && typeof parsed.profiles === 'object' ? parsed.profiles : {};
        data.clans = parsed.clans && typeof parsed.clans === 'object' ? parsed.clans : {};
        data.course = parsed.course && typeof parsed.course === 'object' && parsed.course.runs ? parsed.course : null;
        data.reports = Array.isArray(parsed.reports) ? parsed.reports.filter(r => r && typeof r.tag === 'string' && Array.isArray(r.by) && Array.isArray(r.around)) : [];
        // Profiles that connected once and never played a match are dropped after 30 days, so the file can't grow for ever.
        for (const [id, p] of Object.entries(data.profiles)) {
          const played = p && p.stats && p.stats.matches > 0, seen = p && (p.lastSeen || p.created) || 0;
          if (!p || (!played && !p.cv && !p.clan && !p.ac && !p.chat && Date.now() - seen > 30 * 864e5)) delete data.profiles[id];
        }
      }
    }
  } catch (e) {
    loadError = e.message;
    // Keep the unreadable file for inspection instead of overwriting it.
    try { fs.copyFileSync(FILE, `${FILE}.corrupt-${Date.now()}`); } catch (_) { /* ignore */ }
    console.error('Could not load saved data:', e.message);
  }
}
function saveNow() {
  pending = null; lastSave = Date.now();
  try {
    const tmp = `${FILE}.tmp`;
    fs.writeFileSync(tmp, JSON.stringify(data));
    fs.renameSync(tmp, FILE);
  } catch (e) { console.error('Could not save data:', e.message); }
}
function dirty() {
  if (pending) return;
  pending = setTimeout(saveNow, Math.max(0, 2000 - (Date.now() - lastSave)));
}
function flush() { if (pending) { clearTimeout(pending); saveNow(); } }
function describe() {
  return { file: path.basename(FILE), profiles: Object.keys(data.profiles).length, clans: Object.keys(data.clans).length, persistentDiskConfigured: !!process.env.DATA_DIR, loadError };
}
load();
module.exports = { data, dirty, flush, describe };
