"""phi_summary: per-n minima from the phi_run.py JSON.  usage: python3 phi_summary.py phi_run.json"""
import json, sys
from collections import defaultdict
R = json.load(open(sys.argv[1])); g = defaultdict(list)
for r in R: g[r['n']].append(r)
for n in sorted(g):
    rs = g[n]; t = 5 * n - 6
    mb = min(rs, key=lambda r: r['minbest']); mx = min(rs, key=lambda r: max(p[0] for p in r['per']))
    print(f"n={n} #circ={len(rs)} 5n-6={t} 4(n-1)={4*(n-1)} | min over (family,layer) of best-c drop {mb['minbest']} ({mb['name']}), of any-c drop {min(r['minall'] for r in rs)} | "
          f"min over families of max-layer best-c drop {max(p[0] for p in mx['per'])} ({mx['name']}) | Phi>N: {sum(not r['Phi_le_N'] for r in rs)} | min slack(drop-(n+rl)) {min(r['slack'] for r in rs)} | "
          f"families with a layer < 5n-6: {sum(1 for r in rs if r['minbest'] < t)}; Phi<(5n-6)w-1 among N<=100: {[(r['name'], r['Phi'], r['formula']) for r in rs if r['N'] <= 100 and r['Phi'] < r['formula']][:8]}")
