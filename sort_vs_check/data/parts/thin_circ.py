import sys, pickle
import thin_lib as TL
from thin_lib import norm
from thin_run2 import nf, VN, tt, fams
o = pickle.load(open('thin_open.pkl', 'rb'))
def show(i):
    name, vn, w_, N, kill, p = o[i]
    gs = TL.variants(2, TL.gl(fams[name]))[vn]
    cols = TL.evaluate(tt.ctx, gs); F = cols[4:]
    print('## case', i, name[-34:], vn, 't=', VN[p['t']], "t'=", VN[p['tp']], 'kill', kill, 'g idx', p['g'], "g'(S-index)", p['masked'][0][0], 'witness h', p['masked'][0][1])
    nm = lambda a: VN[a] if a < 4 else 'G%d' % (a - 4)
    T = TL.targets(tt.ctx); on = {}
    for k, tg in enumerate(T): on.setdefault(norm(tg), ('min%d' % k) if k < 2 else ('max%d' % (k - 2)))
    for k, (a, b, op) in enumerate(gs):
        tag = on.get(norm(F[k]), '')
        print('  G%d = op%s(%s,%s)  = %s  %s %s' % (k, ''.join(map(str, op)), nm(a), nm(b), nf(F[k]), tag, 'TRIV' if tt.triv(F[k]) else ''))
for a in sys.argv[1:]: show(int(a))
