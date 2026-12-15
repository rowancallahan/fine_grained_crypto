"""Exact-identity test of the drop lemma proof (P2) on all stored sorter families.
For each (family, extreme key fixing rho):
   X      = restrictions of the NON-output classes of S
   dX     = dim span(1, free inputs, X) = dim U_no|rho            (image of U_no)
   rl     = dim U_no - dX - w                                     (rank loss of non-output wires)
   Rno'   = rank of the NON-output classes of S|rho (outputs := residual sorter)  <= dX - 1 - (n-1)w
   Phi(S) - Phi(S|rho) = w + rl + slack,   slack = (dX - 1 - (n-1)w) - Rno' >= 0
   slack>0 only when a restricted non-output wire becomes (the class of) a residual OUTPUT (or its rank is absorbed there).
Also checks: nonout(S|rho) subset of X classes; |Out'| = (n-1)w distinct nontrivial; residual outputs are wires of S|rho."""
import os
from phi import *
VMAX = int(os.environ.get('VMAX', 12)); root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
bad = 0; cnt = 0; slacks = {}; sub = 0; neg = 0
for fn in files():
    try: c = load(fn)
    except Exception: continue
    if not c or c['n'] < 3 or c['n'] * c['w'] > VMAX: continue
    B = build(c)
    if not exact_sorter(B): continue
    n, w, V = B['n'], B['w'], B['V']; I0 = base(B)
    for k in range(n):
        for val in (0, (1 << w) - 1):
            I1, M, fixed = restrict(B, k, val); cnt += 1
            X = {min(t & M, (t & M) ^ M) for t in I0.nonout}
            Xr = [t & M for t in I0.nonout]
            dX = rank([M] + I1.free + Xr)
            U = [B['FULL']] + B['vt'] + I0.nonout
            rl = rank(U) - dX - w
            slack = (dX - 1 - (n - 1) * w) - I1.Rno
            drop = I0.Phi - I1.Phi
            ok = (drop == w + rl + slack) and slack >= 0 and rl >= 0 and I1.nout == (n - 1) * w and I1.out_ok and not I1.out_triv
            nonout1 = {cc for cc in I1.cls if cc not in I1.outcls}
            if not nonout1 <= (X | I1.triv): sub += 1
            if not ok: bad += 1; print('FAIL', fn, k, val, drop, rl, slack)
            slacks[slack] = slacks.get(slack, 0) + 1
print('fixings', cnt, 'identity/inequality failures', bad, 'nonout(S|rho) not subset of X:', sub, 'slack histogram', dict(sorted(slacks.items())))
