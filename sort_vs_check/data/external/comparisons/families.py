"""Families (subcube / affine-subcube restrictions) for n=3 and gates alive under each, per circuit.
Restriction = for every input wire (key i bit t): ('c', 0/1) or ('l', v, neg) = (negated) literal of free variable v.
alive(g, F) = gate g (live in circuit) whose function on the family is non-constant and not +-(a free variable)."""
import sys, itertools, json
from cmplib import *

def family_list(w):
    """returns list of (name, spec) with spec: dict (key,t)->('c',b) | ('l',var,neg); free vars are strings."""
    fams = []
    keys = (0, 1, 2)
    # (i) third key constant
    for k in keys:
        for c in (0, 1):
            sp = {}
            for i in keys:
                for t in range(w):
                    sp[i, t] = ('c', c) if i == k else ('l', f'k{i}b{t}', 0)
            fams.append((f'fix{k}={c}', sp))
    # (ii) deciding-bit families D(p,q), pair (i,j), third k
    for (i, j, k) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        for p in range(w):
            for q in range(w):
                if p == q: continue
                for ref in ((i, j) if q > p else (i,)):
                    sp = {}
                    for t in range(w):
                        sp[i, t] = ('l', f'a{t}', 0)
                        if t < p: sp[j, t] = ('l', f'a{t}', 0)
                        elif t == p: sp[j, t] = ('l', f'a{t}', 1)
                        else: sp[j, t] = ('l', f'j{t}', 0)
                    r = ref
                    for t in range(w):
                        if t < q: sp[k, t] = sp[r, t]
                        elif t == q: sp[k, t] = ('l', sp[r, t][1], 1 - sp[r, t][2]) if sp[r, t][0] == 'l' else None
                        else: sp[k, t] = ('l', f'k{t}', 0)
                    fams.append((f'D(p={p},q={q}) pair{i}{j} third{k} ref{r}', sp))
    # (iii) near-equal: keys agree above the low t bits
    for t_low in range(1, w):  # t_low=w would be the whole cube (trivial)
        for mode in ('common', 'zero'):
            sp = {}
            for i in keys:
                for t in range(w):
                    if t < w - t_low: sp[i, t] = ('l', f'c{t}', 0) if mode == 'common' else ('c', 0)
                    else: sp[i, t] = ('l', f'k{i}b{t}', 0)
            fams.append((f'near t={t_low} {mode}', sp))
    return fams

def family_rows(w, sp):
    """enumerate assignments of free variables -> list of full input row indices; returns (rows, freevars)."""
    fv = sorted({v[1] for v in sp.values() if v[0] == 'l'})
    rows = []
    for asg in itertools.product((0, 1), repeat=len(fv)):
        m = dict(zip(fv, asg)); r = 0
        for (i, t), v in sp.items():
            b = v[1] if v[0] == 'c' else m[v[1]] ^ v[2]
            r |= b << (i * w + t)
        rows.append(r)
    return rows, fv, 

def alive_sets(n, w, gates, outs, fams, tt=None):
    N = n * w
    tt, M = wires(n, w, gates)
    live = sorted(live_gates(n, w, gates, outs)); res = {}
    for name, sp in fams:
        fv = sorted({v[1] for v in sp.values() if v[0] == 'l'})
        rows = family_rows(w, sp)[0]
        R = len(rows)
        # free-variable literal tables over the family
        lits = set()
        for a, v in enumerate(fv):
            col = tuple((idx >> (len(fv) - 1 - a)) & 1 for idx in range(R))
            lits.add(col); lits.add(tuple(1 - x for x in col))
        A = set()
        for x in live:
            col = tuple((tt[x] >> r) & 1 for r in rows)
            if len(set(col)) == 1 or col in lits: continue
            A.add(x)
        res[name] = A
    return res
