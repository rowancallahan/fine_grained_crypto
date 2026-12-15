"""Task 2 pattern: structural position of the 5th (extra) dead classes"""
import pickle, collections
import numpy as np
import thin_lib as TL
from thin_lib import norm
from thin_run2 import nf, VN, tt, fams
o = pickle.load(open('thin_open.pkl', 'rb'))
rows = []
for i in range(len(o)):
    name, vn, w_, N, kill, p = o[i]
    gs = TL.variants(2, TL.gl(fams[name]))[vn]; F = TL.evaluate(tt.ctx, gs)[4:]
    t_, tp = p['t'], p['tp']
    T = TL.targets(tt.ctx); on = {}
    for k, tg in enumerate(T): on.setdefault(norm(tg), ('min%d' % k) if k < 2 else ('max%d' % (k - 2)))
    cl = TL.classes(tt, F)
    # dead groups under x=y=0 (canonical survivor: unchanged class if exists)
    N0, N1, dead = TL.peel_kill(tt, F, [0, 2])
    gi = p['g']; gm = p['masked'][0][0]; hs = p['masked'][0][1]
    andn = norm(tt.ctx.var[0] & tt.ctx.var[2]); orn = norm(tt.ctx.var[0] | tt.ctx.var[2])
    core = {andn, orn, p['gn'], norm(F[gm])}
    extra = [(d, kd, amb) for d, kd, amb in dead if norm(F[d]) not in core]
    # descendant relation
    def desc(a, b):  # is gate b in the cone of gate a (a reads ... b)?
        seen = set(); st = [a]
        while st:
            u = st.pop()
            if u in seen: continue
            seen.add(u)
            for x in gs[u][:2]:
                if x >= 4: st.append(x - 4)
        return b in seen
    for d, kd, amb in extra:
        n = norm(F[d]); members = cl[n]
        feats = []
        for m in members:
            a, b, op = gs[m]
            if a in (t_, tp) or b in (t_, tp): feats.append('reads_t' if (a == t_ or b == t_) else 'reads_t\'')
            if (a - 4 == gi or b - 4 == gi): feats.append('reads_g')
            if (a - 4 == gm or b - 4 == gm): feats.append("reads_g'")
            if desc(m, gi) : feats.append('below_g')
            if desc(m, gm): feats.append("below_g'")
        rows.append((kill, vn, i, d, on.get(n, ''), kd, sorted(set(feats)), nf(F[d])))
c = collections.Counter()
for r in rows:
    if r[0] == 5: print(r)
    c[(r[4], r[5], tuple(r[6]))] += 1
print()
for k, v in sorted(c.items(), key=lambda x: -x[1]): print(v, k)
