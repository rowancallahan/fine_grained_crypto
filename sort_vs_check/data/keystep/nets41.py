"""(4,1) comparator-network sorters (AND/OR comparators, size 2/comparator): 5 comparators = 10 gates (opt), 6 = 12 (opt+2). All networks."""
import itertools, json, census
from collections import Counter
n, w = 4, 1
pairs = [(p, q) for p in range(n) for q in range(p+1, n)]
def sorts(seq):
    for a in range(1 << n):
        v = [(a >> i) & 1 for i in range(n)]
        for p, q in seq:
            if v[p] > v[q]: v[p], v[q] = v[q], v[p]
        if v != sorted(v): return False
    return True
def build(seq):
    cur = list(range(n)); g = []
    for p, q in seq:
        g.append([[0,0,0,1], cur[p], cur[q]]); mn = n + len(g) - 1
        g.append([[0,1,1,1], cur[p], cur[q]]); mx = n + len(g) - 1
        cur[p], cur[q] = mn, mx
    return dict(n=n, w=w, gates=g, outputs=cur)
for L in (5, 6):
    sets = {}; tot = 0
    for s in itertools.product(pairs, repeat=L):
        if not sorts(s): continue
        tot += 1; c = build(s)
        _, _, V, S, wires = census.load(c)
        key = frozenset(census.cn(x) for x in wires[V:])
        if key in sets: continue
        ks = census.kills_only(c); A = census.analyse(c); rows = census.row(A)
        sets[key] = dict(N=A['N'], maxkill=max(ks), minunion=min(r['union'] for r in rows), mind=min(min(r['d0'], r['d1']) for r in rows),
                         mininter=min(r['inter'] for r in rows), maxinter=max(r['inter'] for r in rows))
    Lx = list(sets.values())
    print(f"L={L} networks {tot} distinct class-sets {len(Lx)} N {sorted(Counter(x['N'] for x in Lx).items())} min maxkill {min(x['maxkill'] for x in Lx)} dist {sorted(Counter(x['maxkill'] for x in Lx).items())} min minunion {min(x['minunion'] for x in Lx)} min|D| {min(x['mind'] for x in Lx)} inter {min(x['mininter'] for x in Lx)}..{max(x['maxinter'] for x in Lx)}")
