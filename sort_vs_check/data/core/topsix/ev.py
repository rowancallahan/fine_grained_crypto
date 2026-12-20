#!/usr/bin/env python3
"""Exact evaluator for N and tie kills. Truth tables = python ints over 2^n rows.
Wires 0..2m-1 inputs: 0..m-1 = a (index 0 MSB), m..2m-1 = b. Gate (j,k,tt): tt[2*x_j+x_k]."""
def var_tables(n):
    R = 1 << n; full = (1 << R) - 1
    t = []
    for i in range(n):
        v = 0
        for r in range(R):
            if (r >> i) & 1: v |= 1 << r
        t.append(v)
    return t, full

def gate(tt, x, y, full):
    nx, ny = full ^ x, full ^ y
    r = 0
    if tt[0]: r |= nx & ny
    if tt[1]: r |= nx & y
    if tt[2]: r |= x & ny
    if tt[3]: r |= x & y
    return r

def run(nin, gates, inputs, full):
    w = list(inputs)
    for j, k, tt in gates:
        w.append(gate(tt, w[j], w[k], full))
    return w

def classes(tabs, nvars_tabs, full):
    """set of nontrivial norm classes among tabs (ints), nvars_tabs = literal tables"""
    triv = {0, full}
    for v in nvars_tabs: triv.add(v); triv.add(full ^ v)
    s = set()
    for f in tabs:
        if f in triv: continue
        s.add(full ^ f if f & 1 else f)
    return s

def N_full(nin, gates):
    v, full = var_tables(nin)
    w = run(nin, gates, v, full)
    return len(classes(w[nin:], v, full))

def restricted(nin, gates, m, c):
    """tie a_top=b_top=c; returns wire tables over 2m-2 vars (vars: a1..,b1..)."""
    n2 = nin - 2
    v, full = var_tables(n2)
    inp = [full if c else 0] + v[:m-1] + [full if c else 0] + v[m-1:]
    return run(nin, gates, inp, full), v, full

def N_tie(nin, gates, m, c):
    w, v, full = restricted(nin, gates, m, c)
    return len(classes(w[nin:], v, full))

def sorter_out_tables(m):
    n = 2*m; R = 1 << n
    outs = [0]*(2*m)
    for r in range(R):
        a = [(r >> i) & 1 for i in range(m)]; b = [(r >> (m+i)) & 1 for i in range(m)]
        va = int(''.join(map(str, a)), 2); vb = int(''.join(map(str, b)), 2)
        lo, hi = (a, b) if va <= vb else (b, a)
        o = lo + hi
        for p in range(2*m):
            if o[p]: outs[p] |= 1 << r
    return outs

def is_sorter(nin, gates, m):
    v, full = var_tables(nin)
    w = run(nin, gates, v, full)
    ws = set(w)
    return all(t in ws for t in sorter_out_tables(m))

def report(nin, gates, m):
    N0 = N_full(nin, gates); k = [N0 - N_tie(nin, gates, m, c) for c in (0, 1)]
    return N0, k
