"""d0^(t): classes of S outside the min closed subfamily containing all output bits except bit j<t of the rank-0 key (const under prefix 0^t of ANY key).
Rigorous: kill'(prefix t of key k := 0, targets = non-const outputs) >= d0^(t) for every k.  Same for rank m-1 and prefix 1^t (d1^(t))."""
import sys, json, random, os
import outdead
from verify_sl import tables, checks, canon
def d_t(c, side, t, seeds=2):
    V, S, FULL, var, wires, ok = tables(c); n, w = c['n'], c['w']; R = checks(c)
    triv = {0} | {canon(x, S, FULL) for x in var}
    G = c['gates']
    cl = [canon(x, S, FULL) for x in var] + [canon(wires[V+t_], S, FULL) for t_ in range(len(G))]
    cw = lambda x: 0 if x == -1 else cl[x]
    r = 0 if side == 0 else n-1
    want = {canon(R['want'][i*w+j], S, FULL) for i in range(n) for j in range(w) if not (i == r and j < t)} - triv
    der = {}
    for g, (op, a, b) in enumerate(G):
        cc = cl[V+g]
        if cc in triv: continue
        der.setdefault(cc, []).append((cw(a), cw(b)))
    def ok_(K):
        av = set(triv)
        for g, (op, a, b) in enumerate(G):
            cc = cl[V+g]
            if cc in K and cc not in av and cw(a) in av and cw(b) in av: av.add(cc)
        return want <= av
    best = None
    for seed in range(seeds):
        need = set(); st = list(want)
        while st:
            x = st.pop()
            if x in need or x in triv: continue
            need.add(x); st.extend(der[x][0])
        K = set(need); order = sorted(K - want); random.Random(seed).shuffle(order)
        for x in order:
            K.discard(x)
            if not ok_(K): K.add(x)
        best = len(K) if best is None else min(best, len(K))
    return R['N'] - best
if __name__ == '__main__':
    for p in sys.argv[1:]:
        c = json.load(open(p)); w = c['w']
        print(os.path.basename(p), 'w=%d' % w, 'side0 d^(t), t=0..w:', [d_t(c, 0, t) for t in range(w+1)], ' side1:', [d_t(c, 1, t) for t in range(w+1)], flush=True)
