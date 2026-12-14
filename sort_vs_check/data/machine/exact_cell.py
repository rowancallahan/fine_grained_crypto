"""Whole-circuit exact synthesis for one cell and size: exact_cell.py KIND n k s timeout"""
import sys, json, time
from circ import target_tables, Circ, verify
from exact import synth
kind, n, k, s, to = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
N = n * k
T = target_tables(kind, n, k)
rows = list(range(1 << N))
TT = [[(t >> x) & 1 for x in rows] for t in T]
t0 = time.time()
r = synth(N, rows, TT, s, timeout=to)
rec = {'kind': kind, 'n': n, 'k': k, 's': s, 'result': r[0], 'time': round(time.time() - t0, 1), 'timeout': to}
if r[0] == 'SAT':
    c = Circ(N, r[1], r[2]); rec['verified'] = verify(c, kind, n, k); rec['circuit'] = c.to_json(kind, n, k)
print(json.dumps(rec), flush=True)
