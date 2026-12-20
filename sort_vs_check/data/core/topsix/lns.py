#!/usr/bin/env python3
"""SAT-based large-neighbourhood search: start from a known sorter, free s random gates (inputs+op),
all else fixed by assumptions; ask for a circuit with both ties killing <= K. Incomplete (finds counterexamples or not).
usage: lns.py m r K seed start_json secs [s_lo s_hi]"""
import sys, json, random, time, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from encode import *
from pysat.solvers import Solver
m, r, K, seed, start, secs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], float(sys.argv[6])
slo, shi = (int(sys.argv[7]), int(sys.argv[8])) if len(sys.argv) > 8 else (5, 8)
rnd = random.Random(seed)
nin = 2*m
c = json.load(open(start))
if 'gates' in c:
    assert c['w'] == m; raw = [(a, b, tuple(tt)) for tt, a, b in c['gates']]
else:   # experiments/sort2_*.json format {m: {gates:[[j,k,tt]]}}
    raw = [(a, b, tuple(tt)) for a, b, tt in c[str(m)]['gates']]
Vt, FULL = var_tables(nin)
# normalise
tabs = list(Vt); gates = []
def opfun(o, x, y):
    return [x & y, x | y, x & (FULL ^ y), (FULL ^ x) & y, x ^ y][o]
for (a, b, tt) in raw:
    f = gate(tt, tabs[a], tabs[b], FULL)
    if f & 1: f = FULL ^ f
    # find op over normalised inputs (j<k)
    found = None
    for j, k in ((a, b), (b, a)):
        if j > k: continue
        for o in range(5):
            if opfun(o, tabs[j], tabs[k]) == f: found = (j, k, o); break
        if found: break
    assert found, 'cannot normalise'
    gates.append(found); tabs.append(f)
while len(gates) < r:
    g = nin + len(gates)
    j, k = sorted(rnd.sample(range(g), 2)); gates.append((j, k, rnd.randrange(5)))
cl, P, G, v, _ = build(m, r, K, 'both', symm=False, used=False)
S = Solver(name='glucose4', bootstrap_with=cl)
def assum(free):
    A = []
    for gi, (j, k, o) in enumerate(gates):
        g = nin + gi
        if g in free: continue
        A += [v('s1', g, j), v('s2', g, k), v('op', g, o)]
    return A
t0 = time.time(); tries = sat = unk = unsat = 0
while time.time() - t0 < secs:
    s = rnd.randint(slo, shi)
    free = set(nin + i for i in rnd.sample(range(r), min(s, r)))
    S.conf_budget(30000)
    res = S.solve_limited(assumptions=assum(free)); tries += 1
    if res is None: unk += 1
    elif res is False: unsat += 1
    else:
        sat += 1
        gl = decode(S.get_model(), G, v)
        print('FOUND', is_sorter(nin, gl, m), report(nin, gl, m), json.dumps(gl), flush=True)
        break
print('LNS m=%d r=%d K=%d seed=%d: tries %d unsat(neigh) %d unknown %d sat %d, %.0fs' % (m, r, K, seed, tries, unsat, unk, sat, time.time()-t0))
