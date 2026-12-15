import sys, json
from advsem import *
path = sys.argv[1]; exact = len(sys.argv) > 2
res = []
E = None
for line in open(path):
    if not line.strip() or line.startswith(('EXH','CALL','TOTAL')): continue
    n, w, g, o = load_enum(line)
    if E is None: E = setup(n, w)
    W = wires(E, g)
    N, rows = evaluate(E, g, exact)
    res.append((max(r[0] for r in rows.values()), N, [r[0] for r in rows.values()], [r[1] for r in rows.values()]))
print(path, 'n=%d w=%d 4w-2=%d' % (n, w, 4*w-2), 'count', len(res))
print(' min over circuits of max kill\'_dce:', min(r[0] for r in res), ' max:', max(r[0] for r in res))
b = min(res); print(' best:', b)
if exact: print(' min of max kill\'_exact:', min(max(r[3]) for r in res))
