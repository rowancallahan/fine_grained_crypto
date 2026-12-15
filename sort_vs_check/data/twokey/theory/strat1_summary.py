"""strat1_summary: per n, min over all available families of E0+E1 (true extras), |Phi\\RX| sums, forced-union (Sigma u Phi)\\RX sums; and count of violations of soundness."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strat1_phi as PH, strat1_sig as SG
from strat1_an import *
rows = collections.defaultdict(list); unsound = 0; nf = 0; RXD = 0
for lab, c in all_families():
    try: A = An(c)
    except Exception: continue
    nf += 1; RX = A.RX()
    e = [len(A.extras(cc)) for cc in (0, 1)]
    ph = [len(PH.phi(A, cc) - RX) for cc in (0, 1)]
    un = [len((PH.phi(A, cc) | SG.sigma(A, cc)) - RX) for cc in (0, 1)]
    for cc in (0, 1):
        if not (PH.phi(A, cc) | SG.sigma(A, cc)) <= A.Dset[cc]: unsound += 1
        if not RX <= A.Dset[cc]: RXD += 1
    rows[A.n].append((sum(e), sum(ph), sum(un), lab))
print('families', nf, 'soundness violations (Phi u Sigma not in D_c)', unsound, ' RuX not in D_c:', RXD)
for n in sorted(rows):
    r = rows[n]
    print(f'n={n}: #fam={len(r)} min(E0+E1)={min(x[0] for x in r)} [{min(r)[3]}]  min(Phi sum)={min(x[1] for x in r)} [{min(r, key=lambda x:x[1])[3]}]  min(forced-union sum)={min(x[2] for x in r)} [{min(r, key=lambda x:x[2])[3]}]')
