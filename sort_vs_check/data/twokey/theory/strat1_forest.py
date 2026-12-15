"""strat1_forest: the 'meet graph' H_c.  For c in {0,1} and every output o in X whose gate is AND/OR-type and ACTIVE on Q_c (gate value on Q_c is its single-1 value / single-0 value),
add an edge between the two input wires (member class or top literal TOP; a low literal or constant cannot occur).  Lemma F (paper): H_c is a forest,
and a non-X vertex has at most one X-neighbour.  We test both, and report |V|, |V\\X|, |V\\(X u R)| per side."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strat1_an import *
import strat1_phi as PH
def hgraph(A, cc):
    V = A.V; cols = A.cols; E = []
    for o in sorted(A.X):
        wi = A.members[o]; op, a, b = A.c['gates'][wi - V]
        if PH.is_xor(op): continue
        ones = sum(op); gv = int(cols[wi][A.sel[cc]][0])
        active = (ones == 1 and gv == 1) or (ones == 3 and gv == 0)
        if not active: continue
        ends = []
        for x in (a, b):
            if x in A.tops: ends.append(('T', x))
            elif x >= V: ends.append(('M', A.mwire[x]))
            else: ends.append(('L', x))
        E.append((o, ends))
    return E
def forest_stats(A, cc):
    E = hgraph(A, cc); par = {}
    def find(u):
        while par.setdefault(u, u) != u: par[u] = par[par[u]]; u = par[u]
        return u
    cyc = 0; verts = set(); bad = 0
    for o, (u, v) in E:
        verts.add(u); verts.add(v)
        if u[0] == 'L' or v[0] == 'L': bad += 1
        ru, rv = find(u), find(v)
        if ru == rv: cyc += 1
        else: par[ru] = rv
    xn = {}
    for o, (u, v) in E:
        for p, q in ((u, v), (v, u)):
            if p[0] == 'M' and p[1] not in A.X and q[0] == 'M' and q[1] in A.X: xn.setdefault(p, set()).add(q)
    multi = sum(1 for p, s in xn.items() if len(s) > 1)
    nonX = {v for v in verts if not (v[0] == 'M' and v[1] in A.X)}
    ext = {v for v in nonX if v[0] == 'M' and v[1] not in A.R}
    return dict(edges=len(E), V=len(verts), nonX=len(nonX), extrasR=len(ext), cycles=cyc, lit=bad, multiX=multi)
if __name__ == '__main__':
    viol = 0
    for lab, c in all_families():
        try: A = An(c)
        except Exception: continue
        for cc in (0, 1):
            s = forest_stats(A, cc)
            if s['cycles'] or s['multiX'] or s['lit']: viol += 1
            print(f"{lab:34s} n={A.n} c={cc} {s}")
    print('VIOLATIONS of forest / one-X-neighbour', viol)
