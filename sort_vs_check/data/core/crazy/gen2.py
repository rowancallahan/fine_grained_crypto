import sys, time
from lib import *
name, kind, a1, a2, r, count, tl = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7])
if kind == 'le': n, outs = spec_le(a1)
else: n, outs = spec_sort(a1, a2)
t0 = time.time()
dist = len(sys.argv) < 9 or sys.argv[8] != 'nodist'
res, st = synth(n, r, outs, count=count, tlimit=tl, verbose=True, distinct=dist, progress=lambda rs: save(name, (n, outs, list(rs), 'partial')))
print(name, 'n', n, 'r', r, 'families', len(res), 'status', st, 'time', round(time.time() - t0, 1), flush=True)
save(name, (n, outs, res, st))
