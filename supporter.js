'use strict';
// The Supporter Pack: an optional, looks-only purchase made on Ko-fi. The game never sees a card number.
//
//   Ko-fi  -> POST /kofi        one shop order was paid; it is remembered here
//   player -> op "claim"        the email they paid with, or the Ko-fi order number, puts the pack on their account
//
// Settings (Render > Environment):
//   KOFI_TOKEN        the verification token from Ko-fi's webhook page
//   KOFI_ITEM_URL     the link to the pack in your Ko-fi shop, like https://ko-fi.com/s/1a2b3c4d5e
//   SUPPORTER_GIVE    usernames that get the pack for free or because a purchase went missing, separated by commas
//   SUPPORTER_TAKE    usernames that lose it, for example after a refund. This one wins.
//
// Emails and order numbers are stored only as keyed fingerprints, never as text.
const crypto = require('crypto');
const PACK = 'supporter', BODY_MAX = 64 * 1024;
const same = (a, b) => crypto.timingSafeEqual(crypto.createHash('sha256').update(String(a)).digest(), crypto.createHash('sha256').update(String(b)).digest());
const namesIn = v => new Set(String(v || '').split(/[,;\s]+/).map(x => x.trim().toLowerCase()).filter(Boolean));

function create({ db, alone, limit, Refusal, env, supporters, profileId }) {
  const token = String(env.KOFI_TOKEN || '').trim(), give = namesIn(env.SUPPORTER_GIVE), take = namesIn(env.SUPPORTER_TAKE);
  const link = /^https:\/\/(?:www\.)?ko-fi\.com\/s\/([A-Za-z0-9]+)\/?(?:\?.*)?$/.exec(String(env.KOFI_ITEM_URL || '').trim());
  const url = link ? `https://ko-fi.com/s/${link[1]}` : '', on = !!(db && token && url); let heard = false, salt = '';
  const why = on || (!token && !env.KOFI_ITEM_URL) ? '' : !db ? 'accounts are off' : !token ? 'KOFI_TOKEN is missing' : !env.KOFI_ITEM_URL ? 'KOFI_ITEM_URL is missing' : 'KOFI_ITEM_URL must look like https://ko-fi.com/s/1a2b3c4d5e';
  if (why) console.error('Supporter Pack is not on sale:', why);
  async function print(kind, text) {
    if (!salt) { await db.add('kofi:salt', { salt: crypto.randomBytes(32).toString('hex') }); salt = (await db.get('kofi:salt')).salt; }
    return crypto.createHmac('sha256', salt).update(`${kind}|${String(text).trim().toLowerCase()}`).digest('hex').slice(0, 40);
  }
  // What this account owns. Also tells the match server which pilot may show it.
  async function itemsOf(id, key) {
    const had = take.has(id) ? [] : give.has(id) ? [PACK] : ((await db.get(`items:${id}`)) || { items: [] }).items;
    const pid = profileId(key); if (had.includes(PACK)) supporters.add(pid); else supporters.delete(pid);
    return had;
  }
  async function record(o) {
    const tx = await print('tx', o.tx), mail = o.email ? await print('mail', o.email) : '';
    await alone('kofi', async () => {   // the same order may be announced twice
      await db.add(`order:${tx}`, { at: Date.now(), left: o.qty, qty: o.qty, for: [] });
      if (mail) { const m = (await db.get(`mail:${mail}`)) || { orders: [] }; if (!m.orders.includes(tx)) { m.orders.push(tx); await db.set(`mail:${mail}`, m); } }
    });
  }
  async function claim(id, key, what, ip) {
    if (!on) throw new Refusal('shop-off', 'The Supporter Pack is not on sale yet.');
    const text = String(what || '').trim().slice(0, 200); if (text.length < 5) throw new Refusal('bad-claim', 'Enter the email you paid with, or your Ko-fi order number.');
    limit(`claim|${ip}`, 12, 36e5); limit(`claim|${id}`, 8, 36e5);
    if (take.has(id)) throw new Refusal('used', 'The pack was removed from this account. Contact the seller on Ko-fi.');
    const now = await itemsOf(id, key); if (now.includes(PACK)) return now;
    return alone('kofi', async () => {
      const uuid = /[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}/i.exec(text);
      const list = text.includes('@') ? ((await db.get(`mail:${await print('mail', text)}`)) || { orders: [] }).orders : [await print('tx', uuid ? uuid[0] : text)];
      const orders = []; for (const h of list) { const o = await db.get(`order:${h}`); if (o) orders.push([h, o]); }
      if (!orders.length) throw new Refusal('not-found', 'No purchase found for that yet. If you just paid, wait a minute and try again. Check for typos, too.');
      const hit = orders.find(([, o]) => o.for.includes(id)) || orders.find(([, o]) => o.left > 0);
      if (!hit) throw new Refusal('used', 'That purchase is already on another account.');
      const [h, o] = hit; if (!o.for.includes(id)) { o.for.push(id); o.left--; await db.set(`order:${h}`, o); }   // first, so a crash can never hand out two
      await db.set(`items:${id}`, { items: [PACK], at: Date.now() }); return itemsOf(id, key);
    });
  }
  // Ko-fi's notice: a form with one field, "data", holding JSON.
  function handle(req, res) {
    const say = (code, text) => { if (!res.headersSent) { res.writeHead(code, { 'Content-Type': 'text/plain' }); res.end(text); } };
    if (!on) { req.resume(); return say(503, 'not set up'); }
    const parts = []; let size = 0;
    req.on('error', () => {});
    req.on('data', d => { size += d.length; if (size <= BODY_MAX) parts.push(d); else { parts.length = 0; say(413, 'too big'); req.destroy(); } });
    req.on('end', async () => {
      if (size > BODY_MAX) return;
      let m = null; try { m = JSON.parse(new URLSearchParams(Buffer.concat(parts).toString('utf8')).get('data')); } catch (e) { /* refused below */ }
      if (!m || typeof m !== 'object') return say(400, 'bad request'); if (typeof m.verification_token !== 'string' || !same(m.verification_token, token)) return say(403, 'wrong token');
      heard = true;
      const items = Array.isArray(m.shop_items) ? m.shop_items.filter(x => x && typeof x === 'object') : [], tx = String(m.kofi_transaction_id || '').trim(), email = typeof m.email === 'string' && m.email.includes('@') ? m.email : '';
      if (/@example\.(?:com|org|net)$/i.test(email.trim()) || /^0{8}-1{4}-2{4}-3{4}-4{12}$/.test(tx)) { console.log('Ko-fi test message received. The webhook works.'); return say(200, 'test ok'); }   // the sample order is public knowledge: never a real purchase
      if (m.type !== 'Shop Order' || !tx) return say(200, 'ignored');   // tips are gifts, nothing is owed for them
      const mine = items.filter(x => String(x.direct_link_code || '').toLowerCase() === link[1].toLowerCase());
      if (items.length && !mine.length) { console.log(`Ko-fi order for another item (${items.map(x => String(x.direct_link_code).slice(0, 40)).join(', ')}); the pack is ${link[1]}.`); return say(200, 'other item'); }
      const qty = Math.max(1, Math.min(50, mine.reduce((n, x) => n + (Number.isInteger(x.quantity) && x.quantity > 0 ? x.quantity : 1), 0)));
      try { await record({ tx, email, qty }); console.log(`Supporter Pack sold (${qty})${email ? '' : ', no email shared: the buyer needs their order number'}.`); say(200, 'ok'); }
      catch (e) { console.error('Ko-fi order could not be saved. Use SUPPORTER_GIVE if the buyer asks:', e.message); say(500, 'try again'); }
    });
  }
  return { itemsOf, claim, handle, info: () => ({ on, url }), describe: () => ({ on, ...(on ? { kofiHeard: heard } : {}), ...(why ? { error: why } : {}) }) };
}
module.exports = { create };
