"""exact NAND search for the full checker: python nand_full.py n w timeout s1 s2 ..."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nand_tools as NT
from circ import target_tables
n = int(sys.argv[1]); w = int(sys.argv[2]); tmo = float(sys.argv[3]); ss = [int(x) for x in sys.argv[4:]]
N = n * w
rows = list(range(1 << N))
Tt = target_tables('check', n, w)
T = [[(Tt[0] >> x) & 1 for x in rows]]
for s in ss:
    t = time.time()
    r = NT.nand_synth(N, rows, T, s, timeout=tmo)
    print(f'n={n} w={w} s={s} {r[0]} {time.time()-t:.1f}s', flush=True)
    if r[0] == 'SAT':
        NT.check_nand_synth(N, rows, T, r[1], r[2])
        print(json.dumps({'n': n, 'w': w, 's': s, 'gates': [g[:2] for g in r[1]], 'out': r[2]}), flush=True)
