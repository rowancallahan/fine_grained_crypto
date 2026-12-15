"""Weak-B overlap measurement on stored 3-key B2 sorters (run: python3 weak_b_overlap.py).

For key k and side c in {0,1} fix key k := c^w.  Over the DISTINCT gate functions G of the circuit (the Lean `gateSet`),
  class of g under (k,c) = restricted function up to complement; g is `alive` if that class is non-trivial
  (not constant, not a literal).  N_c = number of alive classes (= Lean `N (S.image (precomp e_c))`).
A transversal T_c picks one gate per alive class.  OVL(k) = min over transversal pairs (T_0,T_1) of |T_0 & T_1|
(exact, via SAT cardinality search).  Bound used: |G| >= |T_0 u T_1| = N_0 + N_1 - OVL(k).
OVL4w: min overlap of PARTIAL transversals with |T_0|,|T_1| >= 4w (the Lean `WeakNoShareOpen`);
OVLbest2: same with size >= best known 2-key sorter size (9, 17, 24 for w = 2, 3, 4; the cone size).
Also reported: cone measure (gates of the simplified residual circuit, functional merge, `b2kf_lib.kill`) overlap.
"""
import sys, glob, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(HERE, '..', '..')
sys.path.insert(0, os.path.join(D, 'twokey', 'theory'))
from b2kf_lib import load, live, kill, is_sorter, net_circuit, NETS, varsT, evalc
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def restricted_classes(C, k, c):
    """gate index -> normalized restricted truth table (over (n-1)w vars), plus trivial-table set"""
    n, w = C['n'], C['w']; Vp = (n - 1) * w
    vt, full = varsT(Vp); ins = []; q = 0
    for i in range(n):
        for j in range(w):
            if i == k: ins.append(full if c else 0)
            else: ins.append(vt[q]); q += 1
    v = evalc(C, ins, full); N = n * w
    triv = {0} | set(vt)            # normalized constants / literals (vt[p] has bit0 = 0)
    cls = {}
    for gi in live(C):
        t = v[N + gi]; tn = t if not (t & 1) else full ^ t
        cls[gi] = tn
    return cls, triv

def full_tables(C):
    n, w = C['n'], C['w']; vt, full = varsT(n * w); v = evalc(C, vt, full); return v

def min_overlap(P0, P1, gates, cap=60):
    """P0,P1: dict gate->class id (alive only). exact min |T0 & T1| by SAT."""
    gs = sorted(gates)
    idx = {}
    nv = 0
    def new():
        nonlocal nv; nv += 1; return nv
    x = {g: new() for g in gs if g in P0}; y = {g: new() for g in gs if g in P1}
    clauses = []
    for P, var in ((P0, x), (P1, y)):
        by = {}
        for g, cl in P.items(): by.setdefault(cl, []).append(var[g])
        for cl, vs in by.items():
            clauses.append(list(vs))
            for a, b in itertools.combinations(vs, 2): clauses.append([-a, -b])
    both = [g for g in gs if g in x and g in y]
    ov = []
    for g in both:
        o = new(); ov.append(o); clauses.append([-x[g], -y[g], o])
    for K in range(0, len(both) + 1):
        top = nv
        cnf = list(clauses)
        if K < len(ov):
            enc = CardEnc.atmost(lits=ov, bound=K, top_id=top, encoding=EncType.seqcounter)
            cnf += enc.clauses
        s = Cadical153(bootstrap_with=cnf)
        if s.solve(): s.delete(); return K
        s.delete()
    return len(both)

def min_overlap_part(P0, P1, gates, need):
    """min |T0 & T1| over PARTIAL transversals (<=1 gate per class, nontrivial) with |T0|,|T1| >= need."""
    gs = sorted(gates); nv = 0
    def new():
        nonlocal nv; nv += 1; return nv
    x = {g: new() for g in gs if g in P0}; y = {g: new() for g in gs if g in P1}
    clauses = []
    for P, var in ((P0, x), (P1, y)):
        by = {}
        for g, cl in P.items(): by.setdefault(cl, []).append(var[g])
        for cl, vs in by.items():
            for a, b in itertools.combinations(vs, 2): clauses.append([-a, -b])
    both = [g for g in gs if g in x and g in y]; ov = []
    for g in both:
        o = new(); ov.append(o); clauses.append([-x[g], -y[g], o])
    for lits in (list(x.values()), list(y.values())):
        enc = CardEnc.atleast(lits=lits, bound=need, top_id=nv, encoding=EncType.seqcounter)
        nv = max(nv, enc.nv); clauses += enc.clauses
    for K in range(0, len(both) + 1):
        cnf = list(clauses)
        if K < len(ov):
            enc = CardEnc.atmost(lits=ov, bound=K, top_id=nv, encoding=EncType.seqcounter); cnf += enc.clauses
        s = Cadical153(bootstrap_with=cnf)
        if s.solve(): s.delete(); return K
        s.delete()
    return None

def measure(C):
    n, w = C['n'], C['w']; V = full_tables(C); N = n * w
    # distinct gate functions: keep first gate per function
    seen = {}
    for gi in live(C):
        seen.setdefault(V[N + gi], gi)
    G = sorted(seen.values())
    out = []
    for k in range(n):
        cl0, triv = restricted_classes(C, k, 0); cl1, _ = restricted_classes(C, k, 1)
        P0 = {g: cl0[g] for g in G if cl0[g] not in triv}; P1 = {g: cl1[g] for g in G if cl1[g] not in triv}
        N0, N1 = len(set(P0.values())), len(set(P1.values()))
        ovl = min_overlap(P0, P1, G)
        ovp = min_overlap_part(P0, P1, G, 4 * w)
        best2 = {2: 9, 3: 17, 4: 24}[w]
        ovb = min_overlap_part(P0, P1, G, best2)
        # cone measure (earlier functional metric)
        a0 = set(live(C)) - set(kill(C, k, 0, detail=True)[1]); a1 = set(live(C)) - set(kill(C, k, 1, detail=True)[1])
        out.append(dict(key=k, N0=N0, N1=N1, ovl=ovl, ovp=ovp, ovb=ovb, union=N0 + N1 - ovl, cone0=len(a0), cone1=len(a1), coneinter=len(a0 & a1)))
    return len(G), out

def pool():
    P = []
    for p in sorted(glob.glob(D + '/machine/circuits/sort_3_[234].json') + glob.glob(D + '/twokey/newupper/circ_3_*.json')
                    + glob.glob(D + '/twokey/theory/b2kf_out/a_3_*.json')):
        P.append((os.path.relpath(p, D), load(p)))
    for w in (2, 3, 4): P.append((f'ripple-net(3,{w})', net_circuit(3, w, NETS[3])))
    return P

if __name__ == '__main__':
    print('circuit | w | |G| | key: N0 N1 minOVL union(=N0+N1-OVL) | cone0 cone1 coneInter | 8w-5(checker) 7w-1')
    for name, C in pool():
        if not is_sorter(C): print('NOT SORTER', name); continue
        g, rows = measure(C); w = C['w']
        for r in rows:
            print(f"{name} | w={w} | G={g} | key{r['key']}: N0={r['N0']} N1={r['N1']} OVL={r['ovl']} OVL4w={r['ovp']} OVLbest2={r['ovb']} union={r['union']} | cone {r['cone0']} {r['cone1']} {r['coneinter']} | 8w-5={8*w-5} 7w-1={7*w-1}", flush=True)
