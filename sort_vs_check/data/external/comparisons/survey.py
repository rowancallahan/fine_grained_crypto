"""Task 1: per circuit, which pairs have full / prefix comparisons present as live wires (up to complement)."""
from cmplib import *
import json, sys
from collections import Counter
rows = []
for (n, w) in ((3, 1), (3, 2), (3, 3), (3, 4)):
    T = comparison_targets(n, w)
    for name, g, o in pool(n, w):
        hits = detect(n, w, g, o, T)
        full = set(); pref = set(); detail = {}
        for x, ks in hits.items():
            for (kind, i, j, t) in ks:
                pref.add((i, j))
                if t == w: full.add((i, j))
                detail.setdefault((i, j, t), set()).add(kind)
        rows.append(dict(n=n, w=w, name=name, size=len(g), nand=all(op == NAND for _, _, op in g),
                         full=sorted(full), pref=sorted(pref), nfull=len(full), npref=len(pref),
                         detail={f'{i}{j}t{t}': sorted(v) for (i, j, t), v in sorted(detail.items())}))
json.dump(rows, open('survey.json', 'w'), indent=0)
print('cell | #circuits | nfull distribution | npref distribution')
for cell in sorted({(r['n'], r['w']) for r in rows}):
    R = [r for r in rows if (r['n'], r['w']) == cell]
    for kind in ('B2', 'NAND'):
        Rk = [r for r in R if r['nand'] == (kind == 'NAND')]
        if not Rk: continue
        print(cell, kind, len(Rk), 'min size', min(r['size'] for r in Rk), 'full:', sorted(Counter(r['nfull'] for r in Rk).items()), 'pref:', sorted(Counter(r['npref'] for r in Rk).items()))
print('--- smallest circuits per cell/kind')
for cell in sorted({(r['n'], r['w']) for r in rows}):
    for kind in ('B2', 'NAND'):
        Rk = sorted([r for r in rows if (r['n'], r['w']) == cell and r['nand'] == (kind == 'NAND')], key=lambda r: r['size'])
        for r in Rk[:3]: print(cell, kind, r['name'], r['size'], 'full', r['full'], 'pref', r['pref'], r['detail'])
print('--- circuits with npref<3')
for r in rows:
    if r['npref'] < 3: print(r['n'], r['w'], r['name'], r['size'], 'nand' if r['nand'] else 'b2', r['pref'], r['detail'])
