#!/usr/bin/env python3
"""Exact synthesis of a partially specified multi-output function (don't cares) in B2 / NAND by SAT.
spec: N inputs, dict row -> list of outputs (0/1/None); rows absent = don't care.  Returns min circuit (ascending s).
Used to find the minimum one-bit-slice cell of the bit-serial MAX circuit for a given state encoding."""
import itertools, time
from pysat.solvers import Solver

def synth_size(basis, N, spec, s, nout, solver='cadical153'):
    W = N + s; cnt = itertools.count(1); nv = lambda: next(cnt)
    SA = {(k, a): nv() for k in range(N, W) for a in range(k)}
    SB = {(k, b): nv() for k in range(N, W) for b in range(k)}
    G = {(h, i): nv() for h in range(nout) for i in range(W)}
    F = {(k, v): nv() for k in range(N, W) for v in range(4)}
    cl = []
    for h in range(nout):
        cl.append([G[h, i] for i in range(W)])
        for a, b in itertools.combinations(range(W), 2): cl.append([-G[h, a], -G[h, b]])
    for k in range(N, W):
        cl.append([SA[k, a] for a in range(k)]); cl.append([SB[k, b] for b in range(k)])
        for a, b in itertools.combinations([SA[k, a] for a in range(k)], 2): cl.append([-a, -b])
        for a, b in itertools.combinations([SB[k, a] for a in range(k)], 2): cl.append([-a, -b])
        for a in range(k):
            for b in range(k):
                if (basis == 'b2' and b <= a) or (basis == 'nand' and b < a): cl.append([-SA[k, a], -SB[k, b]])
        if basis == 'nand':
            for v, o in enumerate((1, 1, 1, 0)): cl.append([F[k, v] if o else -F[k, v]])
        cl.append([G[h, k] for h in range(nout)] + [SA[k2, k] for k2 in range(k+1, W)] + [SB[k2, k] for k2 in range(k+1, W)])
    for k in range(N, W-1):
        esc = [SA[k+1, k], SB[k+1, k]]
        for b in range(k):
            for b2 in range(b): cl.append(esc + [-SB[k, b], -SB[k+1, b2]])
        for b in range(k):
            for a in range(k):
                for a2 in range(a): cl.append(esc + [-SB[k, b], -SA[k, a], -SB[k+1, b], -SA[k+1, a2]])
    for r, tg in spec.items():
        X = {k: nv() for k in range(N, W)}; L = {k: nv() for k in range(N, W)}; Rv = {k: nv() for k in range(N, W)}
        for h in range(nout):
            if tg[h] is None: continue
            for i in range(W):
                if i < N:
                    if ((r >> i) & 1) != tg[h]: cl.append([-G[h, i]])
                else: cl.append([-G[h, i], X[i] if tg[h] else -X[i]])
        for k in range(N, W):
            for a in range(k):
                if a < N:
                    v = (r >> a) & 1
                    cl.append([-SA[k, a], L[k] if v else -L[k]]); cl.append([-SB[k, a], Rv[k] if v else -Rv[k]])
                else:
                    cl += [[-SA[k, a], -X[a], L[k]], [-SA[k, a], X[a], -L[k]], [-SB[k, a], -X[a], Rv[k]], [-SB[k, a], X[a], -Rv[k]]]
            for va in (0, 1):
                for vb in (0, 1):
                    base = [(-L[k] if va else L[k]), (-Rv[k] if vb else Rv[k])]; f = F[k, 2*va+vb]
                    cl += [base + [-f, X[k]], base + [f, -X[k]]]
    sol = Solver(name=solver, bootstrap_with=cl)
    if not sol.solve(): return None
    m = set(l for l in sol.get_model() if l > 0); gates = []
    for k in range(N, W):
        a = [x for x in range(k) if SA[k, x] in m][0]; b = [x for x in range(k) if SB[k, x] in m][0]
        gates.append([a, b, [int(F[k, v] in m) for v in range(4)]])
    outs = [[i for i in range(W) if G[h, i] in m][0] for h in range(nout)]
    return gates, outs

def check(N, spec, gates, outs):
    for r, tg in spec.items():
        v = [(r >> p) & 1 for p in range(N)]
        for a, b, op in gates: v.append(op[2*v[a]+v[b]])
        for h, o in enumerate(outs):
            if tg[h] is not None and v[o] != tg[h]: return False
    return True

def synth_min(basis, N, spec, nout, smax=20, smin=0):
    for s in range(smin, smax+1):
        r = synth_size(basis, N, spec, s, nout)
        if r:
            assert check(N, spec, *r); return s, r
    return None
