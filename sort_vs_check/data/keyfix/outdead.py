"""d_0, d_1: k-independent output-dead counts.  d_0 = N - (min closed subfamily of S containing outputs of ranks >=1) (greedy upper bd of M => lower bd of d_0),
d_1 = same with ranks <= m-2.  Then kill'(k,0) >= d_0 and kill'(k,1) >= d_1 (rigorous: image of a closed subfamily containing O_{>=1} is closed and contains the residual outputs).
Also prints ordinary kill min/max (verify_sl) and kill'_dce min/max (semantic) for comparison."""
import sys, json, random, os
from verify_sl import tables, checks, canon

def min_closed(c, ranks, seeds=3):
    V, S, FULL, var, wires, ok = tables(c); n, w = c['n'], c['w']; R = checks(c)
    triv = {0} | {canon(x, S, FULL) for x in var}
    G = c['gates']
    cl = [canon(x, S, FULL) for x in var] + [canon(wires[V+t], S, FULL) for t in range(len(G))]
    cw = lambda x: 0 if x == -1 else cl[x]
    want = {canon(R['want'][i*w+j], S, FULL) for i in ranks for j in range(w)} - triv
    classes = {cl[V+t] for t in range(len(G))} - triv
    first = {}
    der = {}
    for t, (op, a, b) in enumerate(G):
        cc = cl[V+t]
        if cc in triv: continue
        der.setdefault(cc, []).append((cw(a), cw(b)))
    def ok_(K):
        avail = set(triv)
        for t, (op, a, b) in enumerate(G):
            cc = cl[V+t]
            if cc in K and cc not in avail and cw(a) in avail and cw(b) in avail: avail.add(cc)
        return want <= avail
    best = None
    for seed in range(seeds):
        # start from DCE of first derivations
        need = set(); st = list(want)
        while st:
            x = st.pop()
            if x in need or x in triv: continue
            need.add(x); st.extend(der[x][0])
        K = set(need)
        order = sorted(K - want); random.Random(seed).shuffle(order)
        for x in order:
            K.discard(x)
            if not ok_(K): K.add(x)
        if best is None or len(K) < best: best = len(K)
    return R['N'], best

if __name__ == '__main__':
    for p in sys.argv[1:]:
        c = json.load(open(p)); m, w = c['n'], c['w']
        N, M0 = min_closed(c, range(1, m))
        N, M1 = min_closed(c, range(0, m-1))
        print(f"{os.path.basename(p)} (m={m},w={w}) N={N} d_0={N-M0} d_1={N-M1}  [2w={2*w},4w={4*w}]", flush=True)
