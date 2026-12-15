"""strat1_sig: local forced deaths.  Sigma_c = members g with an input whose image under Z(0,c) is constant (top literal, constant member) or whose two inputs have equal images up to complement.
(SL1-SL3: such g has image const or equal to image of an earlier wire, so g in D_c.)  Compare |Sigma_c u Phi_c \ RX| with true extras."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strat1_phi as PH
from strat1_an import *
def sigma(A, cc):
    V = A.V; cols = A.cols; sel = A.sel[cc]; S = set(); zero = kf.norm(np.zeros(int(sel.sum()), dtype=np.uint8))
    for mi, wi in enumerate(A.members):
        op, a, b = A.c['gates'][wi - V]
        ia = None if a < 0 else kf.norm(cols[a][sel]); ib = None if b < 0 else kf.norm(cols[b][sel])
        if a < 0 or b < 0 or ia == zero or ib == zero or ia == ib: S.add(mi)
    return S
if __name__ == '__main__':
    tot = []
    for lab, c in all_families():
        try: A = An(c)
        except Exception: continue
        RX = A.RX(); row = []
        for cc in (0, 1):
            Sg = sigma(A, cc); F = PH.phi(A, cc)
            sound = Sg <= A.Dset[cc]
            row.append((len(Sg - RX), len(F - RX), len((Sg | F) - RX), len(A.extras(cc)), sound))
        print(f"{lab:34s} n={A.n} side0 sig={row[0][0]} phi={row[0][1]} union={row[0][2]} E0={row[0][3]} sound={row[0][4]} | side1 sig={row[1][0]} phi={row[1][1]} union={row[1][2]} E1={row[1][3]} sound={row[1][4]} | unionsum-n={row[0][2]+row[1][2]-A.n}")
