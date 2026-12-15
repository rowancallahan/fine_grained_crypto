"""phi2_rank: (b) total non-output rank r1 = Phi - nw of every stored/annealed sorter vs (4n-6)w; deficit = (4n-6)w - r1; min per (n,w).  Reads /tmp/phi2_run.json from phi2_run.py."""
import json, sys, os
from collections import defaultdict
R = json.load(open(os.environ.get('PHI2_JSON', '/tmp/phi2_run.json')))
g = defaultdict(list)
for r in R: g[(r['n'], r['w'])].append((r['name'], r['base']['r1'], r['base']['N'], r['base']['Phi'], r['base']['D']))
for (n, w) in sorted(g):
    t = (4 * n - 6) * w; rows = g[(n, w)]; m = min(rows, key=lambda x: x[1])
    print(f"n={n} w={w} #{len(rows)} (4n-6)w={t} min r1={m[1]} (deficit {t-m[1]}) by {m[0]} N={m[2]} Phi={m[3]} D={m[4]}; min D={min(x[4] for x in rows)} ; machine/new rows: " +
          str([(x[0], x[1]) for x in rows if x[0].startswith(('new_', 'mach_'))][:6]))
