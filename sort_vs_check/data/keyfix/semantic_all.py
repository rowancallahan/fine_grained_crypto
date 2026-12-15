"""Driver: tables for SEMANTIC.md.  python3 semantic_all.py > semantic_out.txt"""
import sys, os, glob, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from semantic import run
D = os.path.dirname(os.path.abspath(__file__)); L = os.path.join(D, '..', 'layermenu')
cap = {  # designated (capped) key = n-1
}
groups = [('capping', sorted(glob.glob(D+'/two_*.json'))+sorted(glob.glob(D+'/adv_*.json'))),
          ('gen', sorted(glob.glob(D+'/gen_*.json'))),
          ('natural', sorted(glob.glob(D+'/plain_*.json'))+sorted(glob.glob(L+'/best_*.json'))+sorted(glob.glob(L+'/ls_*.json'))+sorted(glob.glob(D+'/opt_2_2.json')))]
best = {}
res = {}
for g, fs in groups:
    for f in fs:
        n, w, N, rows = run(f); res[f] = (g, n, w, N, rows)
        if g == 'natural' or 'layermenu' in f: best[(n, w)] = min(best.get((n, w), 10**9), N)
print("best natural N per cell:", best)
print("%-26s %-5s %5s | per key (k: ord0/ord1 | dce0/dce1) | 4w-2" % ('family', 'n,w', 'N'))
for f, (g, n, w, N, rows) in res.items():
    nm = os.path.basename(f)[:-5]
    cells = []
    for k in range(n):
        a, b = rows[(k, 0)], rows[(k, (1 << w)-1)]
        cells.append(f"k{k}:{a['kill']}/{b['kill']}|{a['kdce']}/{b['kdce']}")
    print(f"{g:8s}{nm:26s} ({n},{w}) N={N:5d} " + "  ".join(cells) + f"  [2w={2*w}, 4w-2={4*w-2}]")
print("\nTRADEOFF (overhead = N - Nbest[cell]); cheapest key = key with smallest max-over-sides kill")
for f, (g, n, w, N, rows) in res.items():
    if g == 'natural' or (n, w) not in best: continue
    nm = os.path.basename(f)[:-5]; ov = N - best[(n, w)]
    ck = min(range(n), key=lambda k: max(rows[(k, 0)]['kill'], rows[(k, (1 << w)-1)]['kill']))
    cd = min(range(n), key=lambda k: max(rows[(k, 0)]['kdce'], rows[(k, (1 << w)-1)]['kdce']))
    ko = max(rows[(ck, 0)]['kill'], rows[(ck, (1 << w)-1)]['kill']); kd = max(rows[(cd, 0)]['kdce'], rows[(cd, (1 << w)-1)]['kdce'])
    kd1 = min(r['kdce'] for r in rows.values()); ko1 = min(r['kill'] for r in rows.values())
    print(f"{nm:22s} ({n},{w}) N={N} overhead={ov} (/w={ov/w:.1f}) cheapest key ordinary k{ck}: kill={ko} sum={ko+ov} (4w-2={4*w-2}) | semantic k{cd}: kill'={kd} sum={kd+ov}; min single fixing ord={ko1} sem={kd1}")
