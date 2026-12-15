"""Task 3: (a) DC-comparisons: gate equals LT_t(i,j) (or complement) on all rows where the t-prefixes differ ('keys differ' restriction, NOT a subcube).
(b) subcube/affine-subcube restrictions (families.py + 'differ on a position set P'): is some live gate, non-constant and non-literal on the family,
equal (up to complement) to a comparison LT_t/LE_t of the restricted keys?"""
import itertools, sys, json
from collections import Counter
from families import *

def dc_scan(n, w, g, o, T):
    tt, M = wires(n, w, g); live = sorted(live_gates(n, w, g, o)); N = n * w
    pairs_by_t = {}
    for x in live:
        for (kind, i, j, t), tab in T[0].items():
            if kind != 'LT' or t < 2: continue
            gt_ = T[0][('LE', i, j, t)] ^ M  # LE ^ M = [prefix_i > prefix_j]
            mask = tab | gt_
            d = (tt[x] ^ tab) & mask
            if d == 0 or d == mask:
                if (tt[x] ^ tab) == 0 or (tt[x] ^ tab) == M: continue   # exact comparison, counted by survey
                pairs_by_t.setdefault((i, j, t), []).append(x)
    return pairs_by_t

def family_cmp(n, w, g, o, sp):
    """gates equal to comparison of restricted keys on the family cube."""
    tt, M = wires(n, w, g); live = sorted(live_gates(n, w, g, o))
    fv = sorted({v[1] for v in sp.values() if v[0] == 'l'}); rows = family_rows(w, sp)[0]; R = len(rows)
    K = [[sum(((r >> (i * w + t)) & 1) << (w - 1 - t) for t in range(w)) for r in rows] for i in range(n)]
    lits = set()
    for a in range(len(fv)):
        col = tuple((idx >> (len(fv) - 1 - a)) & 1 for idx in range(R)); lits.add(col); lits.add(tuple(1 - x for x in col))
    tg = {}
    for i in range(n):
        for j in range(i + 1, n):
            for t in range(2, w + 1):
                sh = w - t
                for kind, f in (('LT', lambda x, y: x < y), ('LE', lambda x, y: x <= y)):
                    col = tuple(int(f(K[i][r] >> sh, K[j][r] >> sh)) for r in range(R))
                    if len(set(col)) == 1 or col in lits or tuple(1 - x for x in col) in lits: continue   # trivial on family
                    tg.setdefault(col, []).append((kind, i, j, t)); tg.setdefault(tuple(1 - x for x in col), []).append((kind, i, j, t))
    hits = {}
    for x in live:
        col = tuple((tt[x] >> r) & 1 for r in rows)
        if col in tg: hits[x] = tg[col]
    return hits

def diffP_family(w, P, third='free'):
    """keys 0,1 differ (b=~a) at all positions in P, agree (identified) elsewhere above max(P), free below max(P)? -> variants:
    mode: positions in P: b_t=~a_t; positions not in P: b_t=a_t (identified).  key2 free."""
    sp = {}
    for t in range(w):
        sp[0, t] = ('l', f'a{t}', 0); sp[1, t] = ('l', f'a{t}', 1 if t in P else 0); sp[2, t] = ('l', f'c{t}', 0)
    return sp

if __name__ == '__main__':
    out = {}
    for (n, w) in ((3, 2), (3, 3)):
        T = comparison_targets(n, w); P = pool(n, w)
        # (a)
        cnt = Counter(); tot = Counter()
        for name, g, o in P:
            kind = 'NAND' if all(op == NAND for _, _, op in g) else 'B2'
            d = dc_scan(n, w, g, o, T); tot[kind] += 1
            pr = {(i, j) for (i, j, t) in d}; cnt[kind, len(pr)] += 1
            if kind == 'B2' and len(g) == min(len(x[1]) for x in P if all(op != NAND for _, _, op in x[1])): print('(a) smallest B2', name, len(g), {f'{i}{j}t{t}': len(v) for (i, j, t), v in d.items()})
        print(f'(a) DC-comparison pairs (t>=2, exclusive of exact), cell {n},{w}:', sorted(cnt.items()), dict(tot))
        # (b) families: differ-set families + near-equal + D + fix, which have comparison gates?
        fams = family_list(w)
        for Pset in itertools.chain.from_iterable(itertools.combinations(range(w), r) for r in range(1, w + 1)):
            fams.append((f'differ P={Pset}', diffP_family(w, set(Pset))))
        res = {}
        for name, g, o in P:
            kind = 'NAND' if all(op == NAND for _, _, op in g) else 'B2'
            for fn, sp in fams:
                ty = fn.split('=')[0].split(' ')[0].split('(')[0]
                h = family_cmp(n, w, g, o, sp)
                res.setdefault((kind, ty), [0, 0]); res[kind, ty][1] += 1; res[kind, ty][0] += bool(h)
        print(f'(b) cell {n},{w}: (kind, family type) -> [#(circuit,family) with a comparison gate, total]', res)
