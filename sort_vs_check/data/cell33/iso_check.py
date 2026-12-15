"""iso_check.py -- list all instances (i,a,b,t,g) of the hypotheses of ThinMaskedOpen3 on a family, with Masked / TwoKill status."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iso import *

def instances(C, S, tops, need_kill=3, verbose=False):
    N0 = Ncls(C, S); out = []
    for ii in range(3):
        ti = tops[ii]
        S2 = image(C, S, [(ti, 0)]); N2 = Ncls(C, S2); kill = N0 - N2
        if kill < need_kill: continue
        a, b = [k for k in range(3) if k != ii]
        for (xa, xb) in ((tops[a], tops[b]),):
            x, y = xa, xb
            nonsym = [g for g in S2 if not C.isTriv(g) and not C.sym2(g, x, y)]
            for g in nonsym:
                for t, tp in ((x, y), (y, x)):
                    if not collapse_hyp(C, S2, x, y, g, t): continue
                    K = kset(C, S2, x, y, g)
                    if len(K) != 3: continue
                    S3 = image(C, S2, [(t, 0)])
                    m = masked(C, tp, 0, S3)
                    if not m: continue
                    tk = twokill(C, tp, 0, S3)
                    conc = N2 - Ncls(C, image(C, S2, [(x, 0), (y, 0)]))
                    out.append(dict(i=ii, t=t, tp=tp, g=g, kill_i=kill, mtypes=sorted(set(q[1] for q in m)), twokill=tk is not None, conc=conc,
                                    N3=Ncls(C, S3), ndep=len({C.nm(f) for f in S3 if not C.isTriv(f) and C.dep(f, tp)})))
    return out

if __name__ == '__main__':
    from iso_build import *
    F, Out = build(variant=(sys.argv[1] if len(sys.argv)>1 else 'xor'))
    ins = instances(C, F.set, [0, 2, 4])
    print('instances', len(ins))
    for q in ins: print({k: v for k, v in q.items() if k != 'g'})
