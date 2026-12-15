"""Check: adding a member (NAND of two wires of S, incl. constants/inputs) never lowers drop(S)=M(S)-M(S|rho),
for each (key,side); random families built from sorter circuits plus random NSL families."""
import sys, random, json; sys.path.insert(0, '.')
from keystep_lib import *
rnd = random.Random(7); viol = 0; tot = 0; stats = {}
for (n, w) in [(3,1),(3,2),(4,1),(4,2),(2,3),(5,1)]:
    N = n*w; full, ins = base(N); msk = masks(n, w)
    def drop(fam):
        M0 = Mcount(fam, N, full, full)
        return {kc: M0 - Mcount(fam, N, m, full) for kc, m in msk.items()}
    for trial in range(300):
        # random NSL family: start from inputs/consts, add random members
        fam = set(); wires = list(ins) + [0, full]
        for _ in range(rnd.randrange(1, 40)):
            a, b = rnd.choice(wires), rnd.choice(wires); g = full ^ (a & b); fam.add(g); wires.append(g)
        d0 = drop(fam)
        for _ in range(5):
            a, b = rnd.choice(wires), rnd.choice(wires); g = full ^ (a & b)
            d1 = drop(fam | {g}); tot += 1
            if any(d1[k] < d0[k] for k in d0): viol += 1; print('VIOLATION', n, w)
            d0 = d1; fam = fam | {g}; wires.append(g)
print('checks', tot, 'violations', viol)
