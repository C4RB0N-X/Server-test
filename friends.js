'use strict';
// Friends. They belong to accounts, not to one device, and are kept in the same lasting storage:
//   friends:<account>   { list, in, out }   accounts by id: friends, requests received, requests sent
//   tag:<PILOT ID>      { id }              so a pilot ID still finds its account after a restart
const LIST_MAX = 100, WAIT_MAX = 40;

function create({ db, alone, limit, Refusal, core, profileId, now }) {
  const known = new Map(), tagged = new Set();   // account id -> { user, pid, at }
  async function who(id) {
    const k = known.get(id); if (k && now() - k.at < 6e5) return k;
    const a = await db.get(`acct:${id}`); if (!a) { known.delete(id); return null; }
    const v = { user: a.user, pid: profileId(a.key), at: now() }; if (known.size > 5000) known.clear(); known.set(id, v); return v;
  }
  const read = async id => { const f = (await db.get(`friends:${id}`)) || {}; return { list: f.list || [], in: f.in || [], out: f.out || [] }; };
  const write = (id, f) => db.set(`friends:${id}`, f);
  const drop = (l, id) => { const i = l.indexOf(id); if (i < 0) return false; l.splice(i, 1); return true; };
  const card = async id => { const w = await who(id); return w ? { user: w.user, ...core.social.look(w.pid) } : null; };
  const cards = async ids => (await Promise.all(ids.map(card))).filter(Boolean);
  async function view(id, a) {
    const pid = profileId(a.key), tag = core.social.look(pid).tag; known.set(id, { user: a.user, pid, at: now() });
    if (tag && !tagged.has(tag)) { tagged.add(tag); await db.set(`tag:${tag}`, { id }); }
    const f = await read(id), [list, inn] = await Promise.all([cards(f.list), cards(f.in)]), out = (await Promise.all(f.out.map(who))).filter(Boolean).map(w => ({ user: w.user }));   // a request shows nothing about the other pilot until they accept
    list.sort((x, y) => (y.online ? 1 : 0) - (x.online ? 1 : 0) || x.user.localeCompare(y.user));
    return { friends: { list, in: inn.map(c => ({ user: c.user, name: c.name, rank: c.rank, tag: c.tag })), out } };
  }
  async function find(text) {
    const t = String(text || '').trim().slice(0, 40);
    if (/^[A-Z0-9]{8}$/.test(t)) {
      const pid = core.social.byTag(t), p = pid && await db.get(`pilot:${pid}`); if (p && await who(p.id)) return p.id;
      const kept = await db.get(`tag:${t}`); if (kept && await who(kept.id)) return kept.id;
    }
    if (/^[A-Za-z0-9_-]{3,16}$/.test(t) && await who(t.toLowerCase())) return t.toLowerCase();
    throw new Refusal('nobody', 'No account found. Check the username or pilot ID. They need an account to be your friend.');
  }
  const nudge = async id => { const w = await who(id); if (w) core.social.tell(w.pid, { t: 'friends' }); };
  const OPS = {
    async add(id, a, m) {
      limit(`fr|${id}`, 25, 6e5); const other = await find(m.who); if (other === id) throw new Refusal('self', 'That is you.');
      const said = await alone('friends:*', async () => {
        const me = await read(id), them = await read(other), name = (await who(other)).user;
        if (me.list.includes(other)) throw new Refusal('already', `${name} is already your friend.`);
        if (me.out.includes(other)) throw new Refusal('already', `You already asked ${name}. They have not answered yet.`);
        if (me.list.length >= LIST_MAX) throw new Refusal('full', `You can have up to ${LIST_MAX} friends.`);
        if (me.in.includes(other)) return join(id, me, other, them);   // both asked: that settles it
        if (them.in.length >= WAIT_MAX || me.out.length >= WAIT_MAX) throw new Refusal('full', 'Too many requests are waiting. Try again later.');
        me.out.push(other); them.in.push(id); await write(other, them); await write(id, me); return `Request sent to ${name}.`;
      });
      nudge(other).catch(() => {}); return said;
    },
    async accept(id, a, m) {
      const other = await find(m.who);
      const said = await alone('friends:*', async () => { const me = await read(id), them = await read(other); if (!me.in.includes(other)) throw new Refusal('gone', 'That request is no longer there.'); return join(id, me, other, them); });
      nudge(other).catch(() => {}); return said;
    },
    // Says no to a request, takes one back, or ends a friendship. The other side is not told.
    async remove(id, a, m) {
      const other = await find(m.who);
      return alone('friends:*', async () => { const me = await read(id), them = await read(other); ['list', 'in', 'out'].forEach(k => { drop(me[k], other); drop(them[k], id); }); await write(other, them); await write(id, me); return ''; });
    },
    async invite(id, a, m) {
      limit(`inv|${id}`, 20, 6e5, 'Too many invites. Wait a few minutes.'); const other = await find(m.who), me = await read(id); if (!me.list.includes(other)) throw new Refusal('not-friends', 'You can only invite friends.');
      const party = core.social.party(profileId(a.key)); if (!party) throw new Refusal('no-party', 'Create a party first.');
      const w = await who(other); if (!core.social.tell(w.pid, { t: 'friend-invite', user: a.user, name: party.name, code: party.code })) throw new Refusal('offline', `${w.user} is offline.`);
      return `Invite sent to ${w.user}.`;
    }
  };
  async function join(id, me, other, them) {
    if (me.list.length >= LIST_MAX || them.list.length >= LIST_MAX) throw new Refusal('full', 'One of you already has the most friends allowed.');
    [[me, other], [them, id]].forEach(([f, x]) => { drop(f.in, x); drop(f.out, x); if (!f.list.includes(x)) f.list.push(x); }); await write(other, them); await write(id, me); return `You and ${(await who(other)).user} are now friends.`;
  }
  return async (id, a, m) => { let said = ''; if (m.do) { if (!Object.prototype.hasOwnProperty.call(OPS, m.do)) throw new Refusal('bad-request', 'Unknown request.'); said = await OPS[m.do](id, a, m); } return { ...await view(id, a), said }; };
}
module.exports = { create };
