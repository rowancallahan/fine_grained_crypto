"""Driver: python3 isolation_all.py > isolation_out.txt.  One line per family: worst (max over k, side) kill and kill'_dce, min over (k,side)."""
import sys, os, glob, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from isolation import run
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.join(D, '..')
pats = ['keyfix/two_*.json','keyfix/adv_*.json','keyfix/gen_*.json','keyfix/plain_*.json','keyfix/opt_2_2.json',
        'layermenu/best*.json','layermenu/ls_*.json','layermenu/adv_*.json','layermenu/bzfam/sorter_*.json',
        'cell33/machine_*.json','cell33/hls_*.json','cell33/circuits/*.json','cell33/thin_new/*.json',
        'blockzero/sorter_*.json','keyfix/nat_*.json']
files = []
for p in pats: files += sorted(glob.glob(os.path.join(P, p)))
print("%-34s %-5s %5s | max-kill max-kdce | min-kill min-kdce | 4w-2 4w+4n-10" % ('family', 'n,w', 'N'))
for f in files:
    rel = os.path.relpath(f, P)
    try: n, w, N, rows = run(f)
    except Exception as e:
        print(f"{rel:34s} SKIP {type(e).__name__}: {str(e)[:60]}"); continue
    ks = [r['kill'] for r in rows.values()]; ds = [r['kdce'] for r in rows.values()]
    print(f"{rel:34s} ({n},{w}) N={N:5d} | {max(ks):5d} {max(ds):5d} | {min(ks):5d} {min(ds):5d} | {4*w-2:3d} {4*w+4*n-10:3d}", flush=True)
