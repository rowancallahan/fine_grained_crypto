"""Soundness test of Phi on ALL stored circuits (V <= 12 default).  (a) Phi<=N, (c) drop >= w+rl_noout, identities."""
import sys, os
from phi import *
VMAX = int(os.environ.get('VMAX', 12))
root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
tot = dict(circ=0, fix=0, a_bad=0, c_bad=0, outbad=0, distinct_bad=0, resid_not_wire=0, notexact=0)
bad = []
print("%-60s %2s %2s %5s %5s %5s %5s | maxdrop mindrop minslack" % ("file", "n", "w", "N", "Phi", "Rno", "5n6w1"))
for fn in files():
    try: c = load(fn)
    except Exception as e: continue
    if not c or c['n'] * c['w'] > VMAX or c['n'] < 2: continue
    B = build(c)
    if not exact_sorter(B): tot['notexact'] += 1; continue  # partial families / not sorters
    n, w = B['n'], B['w']
    I0, rows = analyse(B)
    tot['circ'] += 1
    if I0.nout != n * w or len(I0.outcls) != n * w or I0.out_triv: tot['distinct_bad'] += 1; bad.append(('out-distinct', fn))
    if I0.Phi > I0.N: tot['a_bad'] += 1; bad.append(('a', fn, I0.Phi, I0.N))
    sl = []
    for r in rows:
        tot['fix'] += 1
        if not r['hold_c'] and n >= 3: tot['c_bad'] += 1; bad.append(('c', fn, r))
        if not r['out_ok']: tot['resid_not_wire'] += 1; bad.append(('resid', fn, r['k'], r['val']))
        if n >= 3 and r['nout1'] != (n - 1) * w: tot['outbad'] += 1; bad.append(('nout', fn, r))
        sl.append(r['drop'] - r['bound'])
    md = max(r['drop'] for r in rows); mn = min(r['drop'] for r in rows)
    print("%-60s %2d %2d %5d %5d %5d %5d | %4d %4d %4d" % (os.path.relpath(fn, root), n, w, I0.N, I0.Phi, I0.Rno, (5 * n - 6) * w - 1, md, mn, min(sl)))
print(tot); print("BAD:", bad[:20])
