"""For each top-output member o in X: gate type, active side(s), kind of each input (X/R/P/C(c)/other) and death status."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strat1_lib import *
def kind(F, w, R, X, P, C):
    if w in F.tops: return 'TOP'
    if w <= F.ny or w == 0: return 'low' if w else 'zero'
    mi = F.wire_member[w]
    if mi is None: return 'triv'
    k = []
    if mi in X: k.append('X')
    if mi in R: k.append('R')
    if mi in P: k.append('P')
    if mi in C[0]: k.append('C0')
    if mi in C[1]: k.append('C1')
    return '+'.join(k) or 'other'
for p in sys.argv[1:]:
    F = Fam(load(p)); R = F.readers(); thr = F.thresholds(); X = set(thr.values()); P = F.pure_top()
    C = {c: {mi for mi in range(F.N) if len(set(F.img[c][mi])) == 1} for c in (0, 1)}
    D = {c: F.dead(c) for c in (0, 1)}
    print(p)
    for k, mi in sorted(thr.items()):
        gi = F.members[mi]; op, a, b = F.gates[gi]
        print(' thr', k, 'member', mi, op, [kind(F, a, R, X, P, C), kind(F, b, R, X, P, C)], 'dead0', D[0][mi], 'dead1', D[1][mi],
              'in-gate-value-on Q0/Q1', int(F.cols[F.base+gi][F.Q[0]][0]), int(F.cols[F.base+gi][F.Q[1]][0]))
