"""Driver for iso_paul.py (families with N<=900): per family max over (k,side) of [iota, iota+L:=0, iota+L:=best h]."""
import sys, os, glob, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iso_paul import run
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.join(D, '..')
pats = ['keyfix/two_*.json','keyfix/adv_*.json','keyfix/plain_*.json','keyfix/nat_*.json','layermenu/best_*.json','layermenu/ls_*.json',
        'layermenu/adv_*.json','layermenu/bzfam/sorter_*.json','cell33/machine_*.json','cell33/hls_*.json','cell33/circuits/*.json','blockzero/sorter_*.json',
        'keyfix/gen_3_2*.json','keyfix/gen_2_3*.json']
print("%-36s %-5s %5s | max over (k,s) iota / iota+L:=0 / iota+L:=bestH | min over (k,s) same | target" % ('family','n,w','N'))
for p in pats:
    for f in sorted(glob.glob(os.path.join(P, p))):
        t = time.time()
        try: n, w, N, res = run(f)
        except Exception as e: print(os.path.relpath(f, P), 'SKIP', type(e).__name__); continue
        mx = [max(v[i] for v in res.values()) for i in range(3)]; mn = [min(v[i] for v in res.values()) for i in range(3)]
        print(f"{os.path.relpath(f, P):36s} ({n},{w}) N={N:5d} | {mx[0]:4d} {mx[1]:4d} {mx[2]:4d} | {mn[0]:4d} {mn[1]:4d} {mn[2]:4d} | {4*w+4*n-10}  [{time.time()-t:.0f}s]", flush=True)
