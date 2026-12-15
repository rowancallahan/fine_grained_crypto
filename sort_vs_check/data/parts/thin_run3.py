"""Task 2 pattern: step-2 dead groups of each open case, with roles."""
import pickle, sys, collections
import numpy as np
import thin_lib as TL
from thin_lib import norm
from thin_run2 import nf, VN, tt, fams
o = pickle.load(open('thin_open.pkl', 'rb'))
def groups_for(i):
    name, vn, w_, N, kill, p = o[i]
    gs = TL.variants(2, TL.gl(fams[name]))[vn]
    cols = TL.evaluate(tt.ctx, gs); F = cols[4:]
    t_, tp = p['t'], p['tp']
    T = TL.targets(tt.ctx); on = {}
    for k, tg in enumerate(T): on.setdefault(norm(tg), ('min%d' % k) if k < 2 else ('max%d' % (k - 2)))
    Sp = [tt.fix(f, [t_]) for f in F]
    cl = TL.classes(tt, Sp)
    gm = p['masked'][0][0]; gmn = norm(Sp[gm])
    G = {}
    for n, ix in cl.items():
        im = tt.fix(Sp[ix[0]], [tp]); key = 'triv' if tt.triv(im) else norm(im)
        G.setdefault(key, []).append((n, ix[0]))
    res = []
    for key, g in G.items():
        mem = []
        for n, gi in g:
            f = Sp[gi]; rl = []
            if n == gmn: rl.append("g'")
            if n in on: rl.append(on[n])
            if not tt.dep(f, tp): rl.append('indep')
            mem.append((','.join(rl) or '-', nf(f)))
        if key == 'triv' or len(g) > 1: res.append((key == 'triv', mem, nf(tt.fix(Sp[g[0][1]], [tp]))))
    return name, vn, VN[t_], p, kill, res
if __name__ == '__main__':
    sel = sys.argv[1] if len(sys.argv) > 1 else 'id'
    sig = collections.Counter()
    for i in range(len(o)):
        if o[i][1] != sel: continue
        name, vn, t, p, kill, res = groups_for(i)
        print('##', i, name[-38:], vn, 't=' + t, 'kill', kill, 'g\' typ', p['masked'][0][2])
        for tr, mem, im in res:
            print('    ', 'DEAD->triv' if tr else 'MERGE->' + im, mem)
