import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strat1_lib import *
for p in sys.argv[1:]:
    F = Fam(load(p)); 
    D = {c: F.dead(c) for c in (0, 1)}
    R = F.readers(); X = set(F.thresholds().values()); RX = R | X
    P = F.pure_top()
    k0, k1 = sum(D[0]), sum(D[1])
    D0 = {i for i, v in enumerate(D[0]) if v}; D1 = {i for i, v in enumerate(D[1]) if v}
    print(os.path.basename(p), 'n', F.nx, 'N', F.N, '|R|', len(R), '|X|', len(X), '|RuX|', len(RX), 'kill0', k0, 'kill1', k1,
          'RX<=D0', RX <= D0, 'RX<=D1', RX <= D1, 'E0', len(D0 - RX), 'E1', len(D1 - RX), '|P|', len(P), 'P\\RX', len(P - RX))
