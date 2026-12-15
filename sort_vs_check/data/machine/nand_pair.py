"""exact NAND search for the pair comparison [a <= b]: python nand_pair.py w timeout s1 s2 ..."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nand_tools as NT
from nand_study import cmp_target
w = int(sys.argv[1]); tmo = float(sys.argv[2]); ss = [int(x) for x in sys.argv[3:]]
rows, T = cmp_target(w)
for s in ss:
    t = time.time()
    r = NT.nand_synth(2 * w, rows, T, s, timeout=tmo)
    print(f'w={w} s={s} {r[0]} {time.time()-t:.1f}s', flush=True)
    if r[0] == 'SAT':
        NT.check_nand_synth(2 * w, rows, T, r[1], r[2])
        print(json.dumps({'w': w, 's': s, 'gates': [g[:2] for g in r[1]], 'out': r[2]}), flush=True)
