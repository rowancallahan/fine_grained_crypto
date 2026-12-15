"""bz_4_3_1 / bz_3_3_*: anatomy of the readers of layer 1 (and 2) in F_1 = F|Z(0,0): who reads the lower literals?"""
import sys, collections
from strat3_lib import *
import func_n
for nm in ('3_3_1', '3_3_2', '4_3_1'):
    p = os.path.join(D, 'blockzero', 'sorter_%s.json' % nm)
    if not os.path.exists(p): p = os.path.join(D, 'layermenu', 'bzfam', 'sorter_%s.json' % nm)
    if not os.path.exists(p): continue
    c = func_n.bz_to_kf(p); F = Fam(c); n, w, V = F.n, F.w, F.V
    ix = F.zidx([0], [0]); T1 = [t[ix] for t in F.G]; tr1 = F.triv([0])
    lit = {}
    for v in range(V): lit[norm_row(F.cols[v])] = v
    # gate wires: V+t ; classify each gate by kind of inputs
    def kind(a):
        if a == -1: return 'c'
        if a < V: return 'L%d' % (a % w)
        return 'g'
    seen = {}; ct = collections.Counter(); xorcnt = collections.Counter()
    for t, (op, a, b) in enumerate(F.c['gates']):
        k = norm_row(T1[t])
        if k in tr1 or k in seen: continue
        seen[k] = t
        ka, kb = sorted([kind(a), kind(b)])
        ct[(ka, kb, 'xor' if op == (0, 1, 1, 0) else 'andor')] += 1
    print(nm, 'N(F_1)=', len(seen), ' alive classes by (input kinds): ')
    for k, v in sorted(ct.items(), key=lambda kv: -kv[1])[:14]: print('   ', k, v)
    # how many distinct layer-1 / layer-2 literals are read, how many times
    rd = collections.Counter()
    for t in seen.values():
        op, a, b = F.c['gates'][t]
        for x in (a, b):
            if 0 <= x < V and x % w >= 1: rd[x] += 1
    print('   readers per low variable (alive in F_1):', sorted(rd.values()))
