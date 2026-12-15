#!/usr/bin/env python3
"""Item 2: two free keys x,y, n-2 spread constants. Distinct non-trivial output classes (provable LB for NF(S|rho)),
maximised over a by hill-climb (exhaustive tiny); numpy truth tables over 2w vars."""
import sys, itertools, random
import numpy as np
sys.path.insert(0, '.')

def outs2(a, n, w):
    R = 1 << (2 * w); r = np.arange(R)
    x = r & ((1 << w) - 1); y = r >> w
    cols = [x, y] + [np.full(R, v) for v in a]
    s = np.sort(np.stack(cols), axis=0)
    res = []
    for j in range(n):
        for b in range(w):
            res.append(((s[j] >> (w - 1 - b)) & 1).astype(np.uint8))
    return res

def nclass(a, n, w):
    R = 1 << (2 * w); r = np.arange(R)
    triv = set()
    for v in range(2 * w):
        t = ((r >> v) & 1).astype(np.uint8)
        triv.add(np.packbits(t).tobytes()); triv.add(np.packbits(1 - t).tobytes())
    triv.add(np.packbits(np.zeros(R, np.uint8)).tobytes()); triv.add(np.packbits(np.ones(R, np.uint8)).tobytes())
    cls = set()
    for o in outs2(a, n, w):
        p = np.packbits(o).tobytes(); q = np.packbits(1 - o).tobytes()
        if p in triv: continue
        cls.add(min(p, q))
    return len(cls)

if __name__ == '__main__':
    print("two free keys: n w | max distinct nontrivial output classes | nw | a")
    for n, w in [(3,2),(4,2),(3,3),(4,3),(5,3),(5,4)]:
        best = -1; arg = None
        for a in itertools.combinations(range(0, 1 << w), n - 2):
            c = nclass(a, n, w)
            if c > best: best, arg = c, a
        print(n, w, best, n * w, arg, flush=True)
    random.seed(5)
    for n, w in [(5,8),(8,8)]:
        best = -1; arg = None
        for rep in range(3):
            a = sorted(random.sample(range(1, 1 << w), n - 2)); c = nclass(a, n, w)
            for it in range(150):
                bb = list(a); i = random.randrange(n - 2)
                bb[i] = max(1, min((1 << w) - 1, bb[i] + random.choice([-1, 1]) * random.choice([1, 4, 16, 64])))
                if len(set(bb)) < n - 2: continue
                bb.sort(); cb = nclass(bb, n, w)
                if cb >= c: a, c = bb, cb
            if c > best: best, arg = c, a
        ev = [round(i * ((1 << w) - 1) / (n - 1)) for i in range(1, n - 1)]
        print(n, w, best, n * w, arg, "even-spread", ev, nclass(ev, n, w), flush=True)
