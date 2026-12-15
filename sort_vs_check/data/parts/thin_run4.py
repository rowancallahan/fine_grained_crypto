"""Task 2: final-image groups of S-classes under x=y=0 with roles, for every open case; signature statistics."""
import pickle, sys, collections
import numpy as np
import thin_lib as TL
from thin_lib import norm
from thin_run2 import nf, VN, tt, fams
o = pickle.load(open('thin_open.pkl', 'rb'))
def case(i):
    name, vn, w_, N, kill, p = o[i]
    gs = TL.variants(2, TL.gl(fams[name]))[vn]
    F = TL.evaluate(tt.ctx, gs)[4:]
    t_, tp = p['t'], p['tp']
    T = TL.targets(tt.ctx); on = {}
    for k, tg in enumerate(T): on.setdefault(norm(tg), ('min%d' % k) if k < 2 else ('max%d' % (k - 2)))
    cl = TL.classes(tt, F)
    gn = p['gn']; gmS = norm(F[p['masked'][0][0]])
    andn = norm(tt.ctx.var[0] & tt.ctx.var[2]); orn = norm(tt.ctx.var[0] | tt.ctx.var[2])
    G = {}
    for n, ix in cl.items():
        im = tt.fix(F[ix[0]], [0, 2]); key = 'triv' if tt.triv(im) else norm(im)
        G.setdefault(key, []).append(n)
    groups = []
    for key, g in G.items():
        if key != 'triv' and len(g) == 1: continue
        mem = []
        for n in g:
            f = F[cl[n][0]]; rl = []
            if n == andn: rl.append('AND')
            if n == orn: rl.append('OR')
            if n == gn: rl.append('g')
            if n == gmS: rl.append("g'")
            if n in on: rl.append(on[n])
            if not tt.dep(f, 0) and not tt.dep(f, 2): rl.append('indep')
            mem.append(('+'.join(rl) or '-', nf(f), nf(tt.fix(f, [t_])), nf(tt.fix(f, [0, 2]))))
        groups.append((key == 'triv', mem))
    return name, vn, VN[t_], p, kill, groups
if __name__ == '__main__':
    sigs = collections.Counter(); ex = {}
    for i in range(len(o)):
        name, vn, t, p, kill, groups = case(i)
        sig = []
        for tr, mem in groups:
            sig.append(('T' if tr else 'M') + ':' + '|'.join(sorted(m[0] for m in mem)))
        sig = tuple(sorted(sig)); sigs[(kill, sig)] += 1; ex.setdefault((kill, sig), i)
    for (k, s), c in sorted(sigs.items()): print(c, 'kill', k, s, 'ex', ex[(k, s)])
