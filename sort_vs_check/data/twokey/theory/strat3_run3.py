"""n=2, 2-bit keys (w=2): 165 minimal circuits + opt_2_2 + SAT circuits: parallel kills at all four (j,c) and sequential totals."""
import sys, os, json, glob, collections
from strat3_lib import *
import tk
circs = tk.load_json_circs(os.path.join(D, 'experiments', 'circs_2_2_9.json'))
rows = []
for i, c in enumerate(circs):
    F = Fam(c, check=False)
    par = {(j, cc): peel_profile(F, [(j, cc)])[0] for j in range(2) for cc in (0, 1)}
    seq = {(j, cc): peel_profile(F, [(j, cc), (1 - j, 0)]) for j in range(2) for cc in (0, 1)}
    rows.append((i, F.N(F.G, []), {k: v['kill'] for k, v in par.items()}, {k: v['RC'] for k, v in par.items()}, {k: sum(p['kill'] for p in v) for k, v in seq.items()}))
print('n', len(rows), 'N set', collections.Counter(r[1] for r in rows))
# tight = kill == RC ; count circuits tight at >=1,2,.. of the four (j,c)
cnt = collections.Counter()
for r in rows:
    t = [k for k in r[2] if r[2][k] == r[3][k]]
    cnt[len(t)] += 1
print('number of (j,c) in {0,1}^2 where kill == |R u C| per circuit:', dict(cnt))
print('min per-(j,c) kill:', {k: min(r[2][k] for r in rows) for k in rows[0][2]})
print('min over circuits of  max_c kill Z(0,c) + max_c kill Z(1,c):', min(max(r[2][(0, 0)], r[2][(0, 1)]) + max(r[2][(1, 0)], r[2][(1, 1)]) for r in rows))
print('min over circuits of best sequential 2-step total:', min(max(r[4].values()) for r in rows), ' worst:', min(min(r[4].values()) for r in rows))
print('min kill-|RuC| per (j,c):', {k: min(r[2][k] - r[3][k] for r in rows) for k in rows[0][2]})
