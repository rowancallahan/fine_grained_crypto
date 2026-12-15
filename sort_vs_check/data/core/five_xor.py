"""Five (Astra's w=1 four-slice residual; inputs y,B,a,b,c = 0..4) with an XOR control reader.
Reuses data/chain27/five_sat.py (qr: gates 0,1 are q=y&B, r=!y&B). usage: five_xor.py G CTRL [tight] [cube=K]
CTRL = y or B: some gate is XOR(CTRL, u) with u structurally independent of both controls.
tight: q, r are read by no gate; each control is read by exactly one gate besides q, r (Astra's tightest case)."""
import sys, os, time
G = int(sys.argv[1]); CTRL = {'y': 0, 'B': 1}[sys.argv[2]]; rest = sys.argv[3:]
TIGHT = 'tight' in rest; cubes = [a for a in rest if a.startswith('cube=')]
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, '..', 'chain27', 'five_sat.py')).read().split('t0=time.time()')[0]
sys.argv = ['five_sat.py', str(G), 'qr'] + cubes
exec(src)
dep = {0: V('one'), 1: V('one'), 2: V('zero'), 3: V('zero'), 4: V('zero')}
cl.append([V('one')]); cl.append([-V('zero')])
for g in range(G):
    x = NI + g; dep[x] = V('dep', x)
    for (a, c) in pairs[x]:
        sv = V('s', x, a, c)
        cl.append([-sv, -dep[a], dep[x]]); cl.append([-sv, -dep[c], dep[x]]); cl.append([-sv, dep[a], dep[c], -dep[x]])
xr = []
for g in range(2, G):
    x = NI + g
    for (a, c) in pairs[x]:
        if a != CTRL or c < 2: continue
        v = V('xr', x, c); xr.append(v)
        cl += [[-v, V('s', x, a, c)], [-v, -dep[c]], [-v, V('f', x, 0, 1)], [-v, V('f', x, 1, 0)], [-v, -V('f', x, 1, 1)]]
cl.append(xr)
if TIGHT:
    for g in range(2, G):
        x = NI + g
        for (a, c) in pairs[x]:
            if a in (NI, NI + 1) or c in (NI, NI + 1): cl.append([-V('s', x, a, c)])
    for X in (0, 1):
        rd = [V('s', NI + g, a, c) for g in range(2, G) for (a, c) in pairs[NI + g] if X in (a, c)]
        cl += CardEnc.equals(rd, 1, vpool=pool).clauses
t0 = time.time(); s = Cadical153(bootstrap_with=cl); res = s.solve()
print('five_xor', G, sys.argv, 'CTRL', CTRL, 'tight' if TIGHT else '', 'SAT' if res else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
if res:
    m = set(v for v in s.get_model() if v > 0)
    for g in range(G):
        x = NI + g; ac = [p for p in pairs[x] if V('s', x, *p) in m][0]
        print(' g', x, ac, [int(V('f', x, p, q) in m) for p in (0, 1) for q in (0, 1)])
    print(' outs', [[(x, p) for x in range(nodes) for p in (0, 1) if V('o', o, x, p) in m][0] for o in range(NO)])
