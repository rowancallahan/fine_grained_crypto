#!/usr/bin/env python3
"""(3,1): exact min size and enumeration of all optimal sorters (func-tuple blocking, plain encoding extra=0)."""
import sys, os, time, json
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', 'experiments'))
sys.path.insert(0, os.path.dirname(__file__))
import satenum as se
from cmpcheck import *
n, w = 3, 1
for s in range(3, 8):
    t = time.time(); c, dt = se.solve_min('sort', n, w, s)
    print('size', s, 'SAT' if c else 'UNSAT', round(dt, 2), flush=True)
    if c: opt = s; break
cls = cmp_classes(n, w)
circs = []; exhausted = False
for c in se.enumerate_circuits('sort', n, w, opt, mode='func', maxn=100000, tlimit=100):
    if c is None: exhausted = True; break
    circs.append(c)
print('enumerated', len(circs), 'exhausted', exhausted)
stat = {}; sets = {}
for c in circs:
    assert check_sorts(c, n, w)
    cov = coverage(c, n, w, cls); f, p = summarize(cov)
    stat[(f, p)] = stat.get((f, p), 0) + 1
    W, M = wire_tts(c, n, w)
    sets[tuple(sorted(min(v, M ^ v) for v in W[n*w:]))] = 1
print('coverage (pairs with full cmp, pairs with prefix cmp) -> #circuits', stat)
print('distinct gate-function sets', len(sets))
json.dump({'opt': opt, 'circuits': circs, 'exhausted': exhausted}, open(os.path.join(os.path.dirname(__file__), 'sorters_3_1.json'), 'w'))
