"""Upper bound: 3 compare-exchange blocks from the 9-gate (2,2) sorter (found by `adv_sat_n.py 2 2 9 6 all`) -> (3,2) sorter,
CSE by truth table (exact or complement; complement absorbed in consumers). Prints size and kills."""
import json, itertools
from adv_sat_n import tables, verify, menu
G9 = [[0,2,[0,1,1,1]],[0,2,[0,1,0,0]],[0,2,[0,0,0,1]],[0,2,[0,0,1,0]],[1,5,[0,0,1,0]],[3,7,[0,0,1,0]],[8,9,[0,1,1,1]],[3,10,[0,1,1,0]],[1,11,[0,1,1,0]]]
O9 = [6,12,4,10]           # min0, min1, max0, max1 ; inputs 0..3 = a0,a1,b0,b1
n, w = 3, 2; NV = 6; R = 64; full = (1 << R) - 1
tab = [sum(((x >> p) & 1) << x for x in range(R)) for p in range(NV)]   # wire tables
gates = []  # (j,k,tt)
canon = {}  # table -> (wire, comp)
for p in range(NV): canon[tab[p]] = (p, 0); canon[full ^ tab[p]] = (p, 1)
def ev(a, b, tt):
    t = 0
    for bb in (0, 1):
        for cc in (0, 1):
            if tt[2*bb+cc]: t |= (a if bb else full ^ a) & (b if cc else full ^ b)
    return t
def add(j, k, tt):
    """gate over (wire,comp) pairs -> returns (wire,comp)"""
    (wj, cj), (wk, ck) = j, k
    t = [tt[2*(b ^ cj) + (c ^ ck)] for b in (0,1) for c in (0,1)]
    val = ev(tab[wj], tab[wk], t)
    if val in canon: return canon[val]
    tab.append(val); gates.append((wj, wk, tuple(t)))   # raw table may have f(0,0)=1: normalise later via complement flag
    wid = len(tab) - 1; canon[val] = (wid, 0); canon[full ^ val] = (wid, 1); return (wid, 0)
def ce(x, y):
    m = {0: x[0], 1: x[1], 2: y[0], 3: y[1]}
    for gi, (j, k, tt) in enumerate(G9): m[4+gi] = add(m[j], m[k], tt)
    return m[O9[0]], m[O9[1]], m[O9[2]], m[O9[3]]
K = [((0, 0), (1, 0)), ((2, 0), (3, 0)), ((4, 0), (5, 0))]   # key i = (hi,lo) as (wire,comp)
def swap(i, j):
    a, b, c, d = ce(K[i], K[j]); K[i] = (a, b); K[j] = (c, d)
swap(0, 1); swap(1, 2); swap(0, 1)
print('gates', len(gates))
outs = [x for kk in K for x in kk]
# normalise to row0=0 form: if gate table has bit0=1, complement it (consumers' tables are fixed through flip handling)
flip = {}
cg = []
for gi, (j, k, tt) in enumerate(gates):
    w_ = NV + gi
    fj, fk = flip.get(j, 0), flip.get(k, 0)
    t = [tt[2*(b ^ fj) + (c ^ fk)] for b in (0,1) for c in (0,1)]
    f = t[0]; flip[w_] = f
    cg.append((j, k, tuple(v ^ f for v in t)))
circ = {'gates': cg, 'outputs': [o for o, c in outs], 'comp': [0]*6}
# outputs may be complemented w.r.t. normalised wires; verify allows complement
N0, kills = verify(n, w, circ, menu(n, w, 'all'))
print('N distinct', N0, 'kills', kills)
json.dump({'size': len(cg), 'N': N0, 'kills': kills, 'circuit': circ}, open('out/compose_3_2.json', 'w'))
