"""Task 1 summary from survey.json: separate t=1 (single 2-input gate on top bits: trivial) from t>=2 prefixes, and full (t=w>=2)."""
import json
from collections import Counter
rows = json.load(open('survey.json'))
def pairs(r, tmin, tmax_is_w=False):
    s = set()
    for k in r['detail']:
        i, j, t = int(k[0]), int(k[1]), int(k[3:])
        if t >= tmin and (not tmax_is_w or t == r['w']): s.add((i, j))
    return s
print('| cell | kind | #circ | min size | #pairs with t>=2 prefix cmp (count of circuits) | #pairs with FULL cmp (w>=2) | #circuits with no t>=2 prefix cmp at all |')
for cell in sorted({(r['n'], r['w']) for r in rows}):
    if cell[1] == 1: continue
    for kind in ('B2', 'NAND'):
        R = [r for r in rows if (r['n'], r['w']) == cell and r['nand'] == (kind == 'NAND')]
        if not R: continue
        p2 = [len(pairs(r, 2)) for r in R]; pf = [len(pairs(r, 2, True)) for r in R]
        print(f"| {cell} | {kind} | {len(R)} | {min(r['size'] for r in R)} | {sorted(Counter(p2).items())} | {sorted(Counter(pf).items())} | {sum(1 for x in p2 if x == 0)} |")
print()
for cell in ((3, 2), (3, 3), (3, 4)):
    for kind in ('B2', 'NAND'):
        R = sorted([r for r in rows if (r['n'], r['w']) == cell and r['nand'] == (kind == 'NAND') and not pairs(r, 2)], key=lambda r: r['size'])
        if R: print('smallest with NO t>=2 comparison wire:', cell, kind, R[0]['name'], R[0]['size'], 'count', len(R), 'sizes', sorted({r['size'] for r in R})[:6])
# best sizes by pair counts
for cell in ((3, 2), (3, 3), (3, 4)):
    for kind in ('B2', 'NAND'):
        R = [r for r in rows if (r['n'], r['w']) == cell and r['nand'] == (kind == 'NAND')]
        for k in (0, 1, 2, 3):
            S = [r for r in R if len(pairs(r, 2)) == k]
            if S: print(cell, kind, 'pairs(t>=2)=%d' % k, 'min size', min(r['size'] for r in S), 'n', len(S))
print('circuits with >=2 pairs (t>=2):')
for r in rows:
    if len(pairs(r, 2)) >= 2: print(r['n'], r['w'], r['name'], r['size'], r['detail'])
print('circuits with FULL cmp (t=w>=2):')
for r in rows:
    if r['w'] >= 2 and pairs(r, 2, True): print(r['n'], r['w'], r['name'], r['size'], sorted(pairs(r, 2, True)), r['detail'])
