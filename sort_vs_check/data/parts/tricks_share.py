"""Task 1 evidence: structural decomposition of the stored 7w-4 two-key sorter: compare cone (fan-in of the swap flag r),
move-only gates, d_j shared; and sharing(w) = CHECK + ROUTE_ub - SORT with the formulas CHECK=4w-3, ROUTE_ub=4w-2."""
from tricks_lib import *
def cone(gates, N, root):
    s = set(); st = [root]
    while st:
        x = st.pop()
        if x < N or (x - N) in s: continue
        s.add(x - N); st += list(gates[x - N][:2])
    return s
for w in (2, 3, 4, 8, 16, 32):
    n, _, g, o = load_machine(2, w); N = 2 * w
    outs = set(o)
    # e gates: feed >= 2 output gates
    fo = {}
    for k, (a, b, op) in enumerate(g):
        for x in (a, b): fo.setdefault(x, set()).add(k)
    e = [k for k in range(len(g)) if len([t for t in fo.get(N + k, ()) if N + t in outs]) >= 2]
    from collections import Counter
    cnt = Counter(x for k in e for x in g[k][:2] if x >= N)
    r = cnt.most_common(1)[0][0] if cnt else None
    top = [k for k in e if all(x < N for x in g[k][:2])]
    if r is not None and cnt[r] < 2: r = None
    cmp_ = cone(g, N, r) if r else set()
    # d_j in cone and feeding e
    shared_d = [k for k in cmp_ if any(N + k in g[kk][:2] for kk in e)]
    ds = [k for k in range(len(g)) if tuple(g[k][2]) == (0, 1, 1, 0) and all(x < N for x in g[k][:2])]
    print('w=%d size=%d | e-gates=%d compare-cone=%d (CHECK=%d) move-only=%d | d_j gates=%d, in cone=%d, shared (cone & feeds e)=%d' %
          (w, len(g), len(e), len(cmp_), 4 * w - 3, len(g) - len(cmp_), len(ds), len([k for k in ds if k in cmp_]), len(shared_d)))
print()
print('w | SORT_ub | CHECK=4w-3 | ROUTE_ub=4w-2 | sharing_ub = CHECK+ROUTE_ub-SORT_ub | w-1')
sort_ub = {1: 2, 2: 9}
for w in range(1, 9):
    s = sort_ub.get(w, 7 * w - 4); print(w, s, 4 * w - 3, 4 * w - 2, 4 * w - 3 + 4 * w - 2 - s, w - 1)

print()
print('Accounting for the machine 7w-4 family (w >= 3): compare cone = 4w-4 = CHECK - 1 (tie/LSB don\'t-care);')
print('move-only = 3w; shared d_j (interior bits 1..w-2) = w-2;  sharing_ub = 1 + (w-2) = w-1.')
print()
print('Function-level overlap of each stored two-key sorter with the stored minimal checker (classes up to complement, non-literal):')
def classes(n, w, gates):
    free, cols = tables(n, w, gates); N = n * w; out = set()
    key = lambda t: (t ^ 1).tobytes() if t[0] else t.tobytes()
    lit = {key(c) for c in cols[:N]} | {key(np.zeros_like(cols[0]))}
    for c in cols[N:]:
        if key(c) not in lit: out.add(key(c))
    return out
for w in (2, 3, 4):
    S = classes(*load_machine(2, w)[:3]); C = classes(*load_machine(2, w, 'check')[:3])
    print('w=%d  |sorter classes|=%d |checker classes|=%d common=%d' % (w, len(S), len(C), len(S & C)))
import json
for tag, f in (('sort2_msb (17)', 'doubling/sort2_msb.json'),):
    d = json.load(open(os.path.join(ROOT, f)))['3']; g = [tuple(x[:2]) + (tuple(x[2]),) for x in d['gates']]
    S = classes(2, 3, g); C = classes(*load_machine(2, 3, 'check')[:3]); print(tag, 'w=3 common with stored checker:', len(S & C), 'of', len(C))
