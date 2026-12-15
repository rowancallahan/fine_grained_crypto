"""Inclusion-minimal (irredundant) closed subfamily of an SL family containing all sorter outputs.
usage: python3 prune.py fam.json out.json [seed]  -- greedy removal of classes (random order), keeps one gate per class."""
import sys, json, random
from verify_sl import tables, checks, canon

def prune(c, seed=0):
    V, S, FULL, var, wires, ok = tables(c); n, w = c['n'], c['w']
    R = checks(c)
    triv = {0} | {canon(x, S, FULL) for x in var}
    G = c['gates']
    cl = list(canon(x, S, FULL) for x in var) + [canon(wires[V+t], S, FULL) for t in range(len(G))]
    def cw(x): return 0 if x == -1 else cl[x]
    want = {canon(x, S, FULL) for x in R['want']} - triv
    classes = {cl[V+t] for t in range(len(G))} - triv
    def keptw(K):
        kw = set(range(V)) | {-1}
        for t, (op, a, b) in enumerate(G):
            cc = cl[V+t]
            if (cc in K or cc in triv) and a in kw and b in kw: kw.add(V+t)
        return kw
    def avail_set(K):
        return {cw(x) for x in keptw(K)} | triv
    K = set(classes); assert want <= avail_set(K)
    order = sorted(K - want); random.Random(seed).shuffle(order)
    for x in order:
        K.discard(x)
        if not want <= avail_set(K): K.add(x)
    kw = keptw(K); newid = {v: v for v in range(V)}; ng = []
    for t, (op, a, b) in enumerate(G):
        if V+t in kw:
            m = lambda x: -1 if x == -1 else newid[x]
            newid[V+t] = V + len(ng); ng.append([op, m(a), m(b)])
    return dict(n=n, w=w, gates=ng, outputs=[]), len(K)

if __name__ == '__main__':
    c = json.load(open(sys.argv[1])); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    p, k = prune(c, seed); json.dump(p, open(sys.argv[2], 'w'))
    print(sys.argv[1], 'N', checks(c)['N'], '->', k)
