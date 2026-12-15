"""Task 2: GLOBAL vs LOCAL.  For a stored n-key sorter and each input pair (i,j): fix the other keys to constants
(every assignment of all-0 / all-1 per other key; t zeros => i,j occupy output slots t,t+1), and list the gates that stay
non-trivial (not constant, not a literal, first of their function class up to complement).  A_ij = union over assignments."""
import sys, itertools, json
import numpy as np
from tricks_lib import *

def alive_sets(n, w, gates, i, j, canon=False):
    N = n * w; others = [k for k in range(n) if k not in (i, j)]
    res = {}
    for asg in itertools.product((0, 1), repeat=len(others)):
        if canon and any((asg[x] != (0 if others[x] < i else 1)) for x in range(len(others)) if others[x] < i or others[x] > j): continue
        rest = {}
        for k, v in zip(others, asg):
            for b in range(w): rest[k * w + b] = v
        free, cols = tables(n, w, gates, rest)
        V = len(free)
        seen = set(); lit = set()
        for c in cols[:N]:
            if c.size: pass
        # canonical key up to complement
        def key(t): return (t ^ 1).tobytes() if t[0] else t.tobytes()
        for c in cols[:N]: seen.add(key(c))          # constants/literals and free inputs (const key too)
        seen.add(key(np.zeros_like(cols[0])))
        al = set()
        for g in range(len(gates)):
            t = cols[N + g]; k = key(t)
            if k in seen: continue
            seen.add(k); al.add(g)
        res[asg] = al
    return res

def analyse(name, n, w, gates, outs, canon=False):
    size = len(gates)
    pairs = list(itertools.combinations(range(n), 2))
    A = {}; per = {}
    for p in pairs:
        r = alive_sets(n, w, gates, *p, canon=canon); per[p] = r
        A[p] = set().union(*r.values())
    adj = [p for p in pairs if p[1] == p[0] + 1]; non = [p for p in pairs if p not in adj]
    Uadj = set().union(*[A[p] for p in adj]); Uall = set().union(*A.values())
    cnt = {g: sum(g in A[p] for p in pairs) for g in range(size)}
    priv = {p: len([g for g in A[p] if cnt[g] == 1]) for p in pairs}
    shared = len([g for g in range(size) if cnt[g] >= 2]); none = size - len(Uall)
    row = dict(name=name, n=n, w=w, size=size, pairs={}, Uall=len(Uall), Uadj=len(Uadj), shared=shared, none=none,
               sum_priv=sum(priv.values()), sum_A=sum(len(A[p]) for p in pairs))
    for p in pairs:
        sz = [len(s) for s in per[p].values()]
        d = dict(A=len(A[p]), amin=min(sz), amax=max(sz), priv=priv[p])
        if p in non: d['dead_in_adj'] = len(A[p] - Uadj)
        row['pairs'][str(p[0] + 1) + str(p[1] + 1)] = d
    row['nonadj_only'] = len(Uall - Uadj)
    return row

def circuits():
    C = []
    for k, (n, w, g, o) in smallcases().items(): C.append((k + '(SmallCases)' if k != 'net5_9' else 'net5_9 (w=1,18)', n, w, g, o))
    for n, ws in ((2, (2, 3, 4)), (3, (1, 2, 3, 4)), (4, (1, 2, 3, 4)), (5, (1, 2)), (6, (1,))):
        for w in ws:
            try: nn, ww, g, o = load_machine(n, w)
            except Exception: continue
            C.append(('machine sort_%d_%d' % (n, w), nn, ww, g, o))
    return C

if __name__ == '__main__':
    CANON = len(sys.argv) > 1 and sys.argv[1] == 'canon'
    rows = []
    for name, n, w, g, o in circuits():
        if n * w > 20: continue
        assert verify_sort(n, w, g, o) if n * w <= 16 else True
        rows.append(analyse(name, n, w, g, o, canon=CANON))
        r = rows[-1]
        print(name, 'size', r['size'], 'Uall', r['Uall'], 'Uadj', r['Uadj'], 'nonadj_only', r['nonadj_only'], 'shared', r['shared'], 'none', r['none'], 'sum_priv', r['sum_priv'], flush=True)
        for k, d in r['pairs'].items(): print('   pair', k, d, flush=True)
    json.dump(rows, open('tricks_pairs%s.json' % ('_canon' if CANON else ''), 'w'), indent=1)
