"""phi2_meas: candidate measures on a family (all gate wires of a circuit on a sub-cube) and their per-layer drops.
V0 = span(1, free inputs).  Classes = truth tables up to complement.  For a family: Out = nontrivial output classes, S_no = other nontrivial classes.
  N     = |Out|+|S_no|                         (gate-class count)
  Phi   = |Out| + rank(S_no mod V0)            (phi.md)
  Nlin  = #non-output nontrivial classes lying in V0 (pure XORs of inputs, e.g. a^b)
  Ncos  = # distinct nonzero cosets mod V0 among ALL nontrivial classes (outputs included)
  D     = rank(all nontrivial classes mod V0)
  Q1    = |Out| + rank(S_no mod V0) + Nlin
  Q2    = |Out| + #distinct nonzero cosets mod V0 of S_no not equal to an output coset  (outputs counted as classes, others as cosets)
  Q3    = |Out| + rank(S_no mod V0) + rank(S_no mod V0,AND-part)  ... see below (two-level rank): r2 = rank of S_no mod (V0 + Out-span)
"""
import sys, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P

def reducer(vecs):
    basis = {}
    for v in vecs:
        while v:
            h = v.bit_length(); b = basis.get(h)
            if b is None: basis[h] = v; break
            v ^= b
    return basis

def red(basis, v):
    """full reduction (unique remainder mod the span of `basis`): clear every pivot bit, highest first"""
    for h in sorted(basis, reverse=True):
        if (v >> (h - 1)) & 1: v ^= basis[h]
    return v

def measures(cols, m, V, out_wires, gate_wires):
    ai = P.asint
    ones = ai(np.ones(1 << m, dtype=np.uint8))
    free_in = [cols[v] for v in range(V) if cols[v].min() != cols[v].max()]
    B0 = reducer([ones] + [ai(x) for x in free_in])
    triv = {P.nkey(np.zeros_like(cols[0]))} | {P.nkey(cols[v]) for v in range(V)}
    out_cls = {}; 
    for o in out_wires:
        k = P.nkey(cols[o])
        if k not in triv: out_cls[k] = cols[o]
    seen = set(); no = []
    for g in gate_wires:
        k = P.nkey(cols[g])
        if k in triv or k in out_cls or k in seen: continue
        seen.add(k); no.append(cols[g])
    nout = len(out_cls)
    allc = list(out_cls.values()) + no
    red0 = lambda t: red(B0, ai(t))
    no_r = [red0(t) for t in no]; out_r = [red0(t) for t in out_cls.values()]
    nlin = sum(1 for r in no_r if r == 0)
    Bno = reducer(no_r); r1 = len(Bno)
    cos_all = {r for r in no_r + out_r if r}
    outcos = {r for r in out_r if r}
    cos_no_only = {r for r in no_r if r and r not in outcos}
    Ball = reducer(no_r + out_r); D = len(Ball)
    Bout = reducer(out_r); 
    r2 = len(reducer(out_r + no_r)) - len(Bout)       # rank of S_no mod V0+span(Out)
    return dict(N=nout + len(no), Phi=nout + r1, Nlin=nlin, Ncos=len(cos_all), D=D, Q1=nout + r1 + nlin,
                Q2=nout + len(cos_no_only), Q3=nout + r2, nout=nout, r1=r1, r2=r2)

def circ_measures(c, fixed=None, drop_layer=None):
    n, w = c['n'], c['w']; V = n * w
    cols, m, free = P.evaluate(c, fixed)
    gw = list(range(V, len(cols)))
    outs = c['outputs'] if drop_layer is None else [c['outputs'][i * w + j] for i in range(n) for j in range(w) if j != drop_layer]
    return measures(cols, m, V, outs, gw)

if __name__ == '__main__':
    import phi_run
    for nm, d in phi_run.fams(12):
        if not nm.startswith('nat_'): continue
        c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
        r = circ_measures(c); print(nm, {k: r[k] for k in ('N','Phi','Nlin','Ncos','D','Q1','Q2','Q3')}, 'w=',c['w'])
