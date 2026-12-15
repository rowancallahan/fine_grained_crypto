r"""Strategy 2: function-level feasibility of 'reader-only' representations of a threshold gate.
Question: can thr_k(T) = G(p,q) where p, q are READER chains p = op(+-t_a1, w1), w1 = op(+-t_a2, w2), ..., w_{d-1} = op(+-t_ad, z)  (all gates read a top literal, hence all
members of R, so Lemma O's killed inputs add nothing outside R u X), with the terminal z (and zq) an arbitrary function (possibly depending on low variables)?
Pointwise: for every x in {0,1}^n there must exist bits (zp,zq) making the equation true; z can be NON-constant on Q_c (alive, depends on lows) iff both values are allowed at the
all-c point x = c^n for the relevant side c (otherwise z is forced constant on Q_c and dies outside R u X unless z is itself a reader/X).
usage: python3 strat2_chain.py n dp dq   -> for each k lists (feasible, feasible with free terminals at Q_0 or Q_1)"""
import sys, itertools
import numpy as np
OPS = [o for o in itertools.product((0, 1), repeat=4) if sum(o) in (1, 2, 3) and not (sum(o) == 2 and o[0] == o[1])]  # no degenerate; xor kept
OPS = [o for o in OPS if not (sum(o) == 2 and (o[0] == o[1] or o[0] == o[2]) and not (o[0] == o[3] and o[1] == o[2]))]
OPS = [o for o in OPS if sum(o) in (1, 3) or (sum(o) == 2 and o[0] == o[3])]
def partitions(m, maxv):
    """restricted-growth assignments of m positions to tops 0..maxv-1"""
    def rec(i, cur, mx):
        if i == m: yield tuple(cur); return
        for v in range(min(mx + 2, maxv)):
            yield from rec(i + 1, cur + [v], max(mx, v))
    yield from rec(0, [], -1)

def run(n, dp, dq, kmax=None):
    X = np.array(list(itertools.product((0, 1), repeat=n)), dtype=np.int64)    # points
    wt = X.sum(1)
    opn = np.array(OPS)                                                       # (K,4)
    def chain(opsel, tops, z):
        """opsel: list of op indices, tops: list of top idx; z array over points (P,) or (P,2) with z dims; returns output array"""
        cur = z
        for o, t in reversed(list(zip(opsel, tops))):
            idx = 2 * X[:, t][:, None] + cur if cur.ndim == 2 else 2 * X[:, t] + cur
            cur = opn[o][idx]
        return cur
    res = {}
    zz = np.array([0, 1])
    for k in range(2, n):                                  # k=1,n trivial (readers)
        target = (wt >= k).astype(np.int64)
        found = None
        for tp in partitions(dp + dq, n):
            tpp, tqq = tp[:dp], tp[dp:]
            for ops_p in itertools.product(range(len(OPS)), repeat=dp):
                # p over points and z in {0,1}: P(point, z)
                Zp = np.stack([np.zeros(len(X), np.int64), np.ones(len(X), np.int64)], 1)  # (P,2)
                pv = chain(ops_p, tpp, Zp)               # (P,2): p value for zp=0/1
                for ops_q in itertools.product(range(len(OPS)), repeat=dq):
                    qv = chain(ops_q, tqq, Zp)
                    for g in range(len(OPS)):
                        # ok[x, zp, zq]
                        gi = 2 * pv[:, :, None] + qv[:, None, :]
                        out = opn[g][gi]
                        ok = out == target[:, None, None]
                        if not ok.reshape(len(X), 4).any(1).all(): continue
                        # free terminal at Q_0 (x=0..0) or Q_1 (x=1..1): both zp values allowed (some zq) , and both zq values allowed
                        def freeAt(pt):
                            o = ok[pt]; return o.any(1).all() and o.any(0).all()   # zp free & zq free
                        fr = (freeAt(0), freeAt(len(X) - 1))
                        key = (True, fr)
                        if found is None or (fr != (False, False) and found[1] == (False, False)): found = (True, fr, tp, ops_p, ops_q, g)
                        if found[1] != (False, False): break
                    if found and found[1] != (False, False): break
                if found and found[1] != (False, False): break
            if found and found[1] != (False, False): break
        res[k] = found
        print('n=%d k=%d dp=%d dq=%d ->' % (n, k, dp, dq), 'INFEASIBLE' if found is None else 'feasible, terminals free at (Q0,Q1)=%s tops=%s' % (found[1], found[2]), flush=True)
    return res

if __name__ == '__main__':
    n, dp, dq = map(int, sys.argv[1:4]); run(n, dp, dq)
