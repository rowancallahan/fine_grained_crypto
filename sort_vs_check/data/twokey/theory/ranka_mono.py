"""ranka_mono: candidate (ii)/(iii): is the layer drop monotone/subadditive?  For all pairs a=(j,c), b=(j',c'), j!=j':
   drop_ab := D(S) - D(S|Z_a & Z_b);  test  drop_ab <= rl_a + rl_b  (subadditivity)  <=>  rl_b(S|Z_a) <= rl_b(S) (monotone under restriction).
Violations are counterexamples; if none, D(S) <= sum_t rl_S(j_t,c_t) for every peel order, hence max_{j,c} rl >= D(S)/w."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, phi_lib as P, ranka_lib as L

def D_on(allv, sel, m):
    return P.gf2_rank([L.vec(t[sel]) for t in allv]) - (m + 1)

def test(c):
    n, w = c['n'], c['w']; V = n * w
    cols, allv = L.setup(c)
    D = P.gf2_rank([L.vec(t) for t in allv]) - 1 - V
    rl = {}
    for j in range(w):
        for cc in (0, 1): rl[(j, cc)] = D - D_on(allv, L.zmask(c, [(j, cc)]), V - n)
    worst = None; viol = 0; tot = 0
    for a in rl:
        for b in rl:
            if a[0] >= b[0]: continue
            sel = L.zmask(c, [a]) & L.zmask(c, [b])
            d_ab = D - D_on(allv, sel, V - 2 * n)
            tot += 1; sl = rl[a] + rl[b] - d_ab
            if sl < 0: viol += 1
            if worst is None or sl < worst[0]: worst = (sl, a, b, rl[a], rl[b], d_ab)
    return D, viol, tot, worst

if __name__ == '__main__':
    import phi_run
    for name, d in phi_run.fams(int(os.environ.get('MAXV', 12))):
        if d['w'] < 2: continue
        try:
            c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
            if not P.sort_ok(c): continue
            D, viol, tot, worst = test(c)
            print(name, 'n', c['n'], 'w', c['w'], 'D', D, 'violations', viol, '/', tot, 'worst slack', worst, flush=True)
        except Exception as e: print('ERR', name, repr(e), flush=True)
