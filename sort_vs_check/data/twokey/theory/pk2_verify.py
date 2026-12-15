"""pk2_verify.py circuit.json : exact-sorter check + rlSide (all keys, both sides) via the independent keyfix/phi.py library
(rl = dim ker(restriction | span(1,inputs,non-output classes)) - w, Lean rlNo) on the full wire set (dead gates included, so >= live-cone value)."""
import sys, os, json
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..', '..', 'keyfix'))
import phi
for fn in sys.argv[1:]:
    c = phi.load(fn); B = phi.build(c); ok = phi.exact_sorter(B); I0 = phi.base(B); r = []
    for k in range(c['n']):
        for val in (0, (1 << c['w']) - 1):
            I1, M, fx = phi.restrict(B, k, val); r.append(phi.rl_noout(B, I0, M, fx)[0])
    print(os.path.basename(fn), 'n,w=', c['n'], c['w'], 'gates', len(c['gates']), 'exact', ok, 'rl', r, 'max', max(r), '4w-3 =', 4*c['w']-3, '3w-1 =', 3*c['w']-1)
