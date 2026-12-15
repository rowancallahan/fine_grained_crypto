"""per-output forced cones: cone_c(o) = Phi_c seeded with {o} alone; sizes outside R u X and pairwise overlaps"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strat1_phi as PH
from strat1_an import *
def phi_seed(A, cc, seed):
    X0 = A.X; A.X = set(seed)
    try: F = PH.phi(A, cc)
    finally: A.X = X0
    return F
if __name__ == '__main__':
    pat = sys.argv[1] if len(sys.argv) > 1 else ''
    for lab, c in all_families():
        if pat not in lab: continue
        try: A = An(c)
        except Exception: continue
        RX = A.RX()
        for cc in (0, 1):
            cones = {o: phi_seed(A, cc, [o]) - RX - {o} for o in sorted(A.X)}
            sizes = [len(v) for v in cones.values()]
            ov = [len(cones[a] & cones[b]) for a, b in itertools.combinations(cones, 2)]
            allu = set().union(*cones.values()) if cones else set()
            print(f"{lab:34s} c={cc} cone-extra sizes {sizes} pairwise-overlaps {ov} union {len(allu)}")
