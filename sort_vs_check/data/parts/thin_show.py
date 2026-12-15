import pickle, sys
import numpy as np
import thin_lib as TL
from thin_lib import norm
from thin_run2 import nf, VN, tt, fams
o = pickle.load(open('thin_open.pkl', 'rb'))
idx = [int(a) for a in sys.argv[1:]]
for i in idx:
    name, vn, w_, N, kill, p = o[i]
    gs = TL.variants(2, TL.gl(fams[name]))[vn]
    cols = TL.evaluate(tt.ctx, gs); F = cols[4:]
    t_, tp = p['t'], p['tp']
    print('##', i, name[-35:], vn, 't', VN[t_], "t'", VN[tp], 'N', N, 'kill', kill)
    T = TL.targets(tt.ctx); on = {}
    for k, tg in enumerate(T): on[norm(tg)] = ('min%d' % k) if k < 2 else ('max%d' % (k - 2))
    Sp = [tt.fix(f, [t_]) for f in F]
    cl = TL.classes(tt, Sp)
    gm = p['masked'][0][0]; print(" masking g' (gate %d):" % gm, nf(Sp[gm]), 'witness h', p['masked'][0][1])
    groups = {}
    for n, ix in cl.items():
        im = tt.fix(Sp[ix[0]], [tp]); groups.setdefault('triv' if tt.triv(im) else nf(im), []).append((nf(Sp[ix[0]]), on.get(n, ''), ix[0], tt.dep(Sp[ix[0]], tp)))
    for k, g in groups.items(): print('  image', k, '<-', g)
