"""b2pb_verify.py circuit.json [k c]: (1) exhaustive sorter check (key i bit j at wire i*w+j, j=0 MSB; outputs rank-major ascending);
(2) per-bit kill'_j (MSB first) for key k := c, exact MaxSAT.  Default: b2pb_bucket_5_3.json, k=0, c=1 -> expect kill' = [24, 10, 3]."""
import sys, json, itertools
sys.path.insert(0, '.')
from b2pb_lib import *
p = sys.argv[1] if len(sys.argv) > 1 else 'b2pb_bucket_5_3.json'
k = int(sys.argv[2]) if len(sys.argv) > 2 else 0; c = int(sys.argv[3]) if len(sys.argv) > 3 else 1
C = json.load(open(p)); n, w = C['n'], C['w']; N = n * w
ok = True
for x in range(1 << N):
    v = [(x >> i) & 1 for i in range(N)]
    for a, b, tt in C['gates']: v.append(tt[2 * v[a] + v[b]])
    key = lambda blk: int(''.join(str(v[o]) for o in blk), 2)
    outs = [key(C['outputs'][r * w:(r + 1) * w]) for r in range(n)]
    ins = sorted(int(''.join(str((x >> (i * w + j)) & 1) for j in range(w)), 2) for i in range(n))
    if outs != ins: ok = False; break
print('sorter:', ok, 'gates', len(C['gates']), 'live', len(live(C)))
rows = perbit(C, k, c, list(range(w)), 'sem', 60)
print('M by prefix j=0..w:', [r['M'] for r in rows], 'exact:', all(r['exact'] for r in rows))
print("per-bit kill'_j:", [r['kp'] for r in rows[1:]])
for r in rows[1:]: print({x: r[x] for x in ('j', 'kp', 'T', 'O', 'Gin', 'RdT', 'RdM', 'merges', 'syn')})
