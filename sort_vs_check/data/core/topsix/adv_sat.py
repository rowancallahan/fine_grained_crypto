#!/usr/bin/env python3
"""Adversarial SAT driver. usage: adv_sat.py m r K solver [kmode both|none|0|1] [sym|nosym]
Run under `timeout 120`. kmode none = plain synthesis sanity check (no kill constraint)."""
import sys, json, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from encode import *
from pysat.solvers import Solver
m, r, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
solver = sys.argv[4] if len(sys.argv) > 4 else 'cadical153'
kmode = sys.argv[5] if len(sys.argv) > 5 else 'both'
symm = (sys.argv[6] if len(sys.argv) > 6 else 'sym') == 'sym'
cl, P, G, v, nin = build(m, r, K, kmode, symm)
t0 = time.time()
S = Solver(name=solver, bootstrap_with=cl)
res = S.solve()
print('m=%d r=%d K=%d mode=%s: %s  (%.1fs, %d vars, %d clauses)' % (m, r, K, kmode, 'SAT' if res else 'UNSAT', time.time()-t0, P.top, len(cl)), flush=True)
if res:
    gates = decode(S.get_model(), G, v)
    print('sorter:', is_sorter(nin, gates, m), ' N,kills =', report(nin, gates, m))
    print('GATES', json.dumps(gates))
