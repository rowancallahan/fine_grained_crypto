#!/usr/bin/env python3
"""Shared helpers: clamp / merge families, class counting, SAT min family size (NF).
Truth tables are python ints over rows r in [0,2^m): bit r of table = f(row r); variable v of row r
is (r>>v)&1 (variable 0 = LSB of the free word; bit 0 of a word = MSB is handled by `bits`)."""
import itertools, sys, subprocess, json, time, multiprocessing as mp

def tt_of(fn, m):
    t = 0
    for r in range(1 << m):
        if fn(r): t |= 1 << r
    return t

def classes(tts, m):
    """distinct non-trivial classes up to complement (N) among truth tables on m vars; also exact count M-style (no complement)."""
    full = (1 << (1 << m)) - 1
    lits = set()
    for v in range(m):
        t = tt_of(lambda r: (r >> v) & 1, m); lits.add(t); lits.add(full ^ t)
    triv = lits | {0, full}
    N = set(min(t, full ^ t) for t in tts if t not in triv)
    Mx = set(t for t in tts if t not in (0, full) and not any(t == tt_of(lambda r, v=v: (r >> v) & 1, m) for v in range(m)))
    return N, Mx

# ---- clamp family: one free key x (w bits), constants a_1<..<a_{n-1}
def clamp_tts(a, n, w):
    """returns list of truth tables (over the w bits of x; variable v = bit v of x as integer, i.e. LSB=var0) for
    out_j bit b (b=0 MSB), j=0..n-1."""
    aa = [0] + list(a) + [(1 << w) - 1]
    outs = []
    for j in range(n):
        lo, hi = aa[j], aa[j + 1]
        for b in range(w):
            sh = w - 1 - b
            outs.append(tt_of(lambda x: ((min(max(x, lo), hi)) >> sh) & 1, w))
    return outs

def sorted_check(a, n, w):
    for x in range(1 << w):
        s = sorted(list(a) + [x])
        aa = [0] + list(a) + [(1 << w) - 1]
        for j in range(n):
            assert s[j] == min(max(x, aa[j]), aa[j + 1])
    return True

def thresholds(a, w):
    return [tt_of(lambda x, t=t: x >= t, w) for t in a]

# ---- SAT: min size family, modes 'nand' (M: exact functions, NAND gates, constants+literals free) or 'b2' (N: any 2-input op, classes up to complement)
from pysat.solvers import Solver

def build(targets, m, s, mode):
    R = 1 << m
    full = (1 << R) - 1
    wires = []   # input wires truth tables
    for v in range(m): wires.append(tt_of(lambda r, v=v: (r >> v) & 1, m))
    if mode == 'nand': wires += [0, full]
    I = len(wires); W = I + s
    cnt = itertools.count(1)
    X = {(i, r): next(cnt) for i in range(I, W) for r in range(R)}
    S = {(i, j, k): next(cnt) for i in range(I, W) for k in range(i) for j in range(k)} if mode == 'b2' else \
        {(i, j, k): next(cnt) for i in range(I, W) for k in range(i) for j in range(k + 1)}
    F = {(i, c): next(cnt) for i in range(I, W) for c in (1, 2, 3)} if mode == 'b2' else {}
    G = {(h, i): next(cnt) for h in range(len(targets)) for i in range(W)}
    cl = []
    def val(i, r): return (wires[i] >> r) & 1 if i < I else None
    def lit(i, r, v):
        if i < I: return (wires[i] >> r & 1) == v
        return X[i, r] if v else -X[i, r]
    for h, t in enumerate(targets):
        cl.append([G[h, i] for i in range(W)])
        for i in range(W):
            for comp in ((0, 1) if mode == 'b2' else (0,)):
                pass
            for r in range(R):
                tv = (t >> r) & 1
                if mode == 'b2':
                    # equal or complement: use aux phase var per (h,i) -> encode with P[h,i]
                    pass
    if mode == 'b2':
        P = {(h, i): next(cnt) for h in range(len(targets)) for i in range(W)}   # P=1 means wire = complement of target
        for h, t in enumerate(targets):
            for i in range(W):
                for r in range(R):
                    tv = (t >> r) & 1
                    # G -> wire(r) == tv xor P
                    for pv in (0, 1):
                        l = lit(i, r, tv ^ pv)
                        c = [-G[h, i], (P[h, i] if pv == 0 else -P[h, i])]  # if P != pv skip
                        # clause: not G or (P==pv -> wire==tv^pv)  => [-G, (pv? -P : P), l]
                        c = [-G[h, i], (-P[h, i] if pv else P[h, i])]
                        if l is True: continue
                        if l is not False: c.append(l)
                        cl.append(c)
    else:
        for h, t in enumerate(targets):
            for i in range(W):
                for r in range(R):
                    l = lit(i, r, (t >> r) & 1)
                    if l is True: continue
                    cl.append([-G[h, i]] + ([] if l is False else [l]))
    for i in range(I, W):
        sel = [S[i, j, k] for k in range(i) for j in range(k + (0 if mode == 'b2' else 1)) if (i, j, k) in S]
        cl.append(sel)
        for a, b in itertools.combinations(sel, 2): cl.append([-a, -b])
        for (ii, j, k), sv in [(key, S[key]) for key in S if key[0] == i]:
            for r in range(R):
                for u in (0, 1):
                    for v in (0, 1):
                        lj, lk = lit(j, r, u), lit(k, r, v)
                        base = [-sv]
                        skip = False
                        for l in (lj, lk):
                            if l is False: skip = True
                            elif l is not True: base.append(-l)
                        if skip: continue
                        if mode == 'nand':
                            out = 0 if (u and v) else 1
                            cl.append(base + [X[i, r] if out else -X[i, r]])
                        else:
                            # op f(u,v): f(0,0)=0, f01=F1,f10=F2,f11=F3 ; idx 0 -> out 0
                            if u == 0 and v == 0:
                                cl.append(base + [-X[i, r]])
                            else:
                                f = F[i, (u << 1 | v) if (u, v) != (0, 1) else 1] if False else F[i, {(0, 1): 1, (1, 0): 2, (1, 1): 3}[(u, v)]]
                                cl.append(base + [-f, X[i, r]]); cl.append(base + [f, -X[i, r]])
        use = [S[key] for key in S if key[0] > i and i in key[1:]]
        use += [G[h, i] for h in range(len(targets))]
        cl.append(use)
    for i in range(I, W - 1):
        keys = [key for key in S if key[0] == i]
        for (_, j, k) in keys:
            for (_, j2, k2) in [key for key in S if key[0] == i + 1]:
                if (k2, j2) < (k, j): cl.append([-S[i, j, k], -S[i + 1, j2, k2]])
    return I, W, S, G, cl, wires

def _run(q, targets, m, s, mode):
    I, W, S, G, cl, wires = build(targets, m, s, mode)
    sol = Solver(name='cadical153', bootstrap_with=cl)
    q.put(bool(sol.solve()))

def feasible(targets, m, s, mode, cap=120):
    """True / False / None(timeout)."""
    if not targets: return True
    q = mp.Queue()
    p = mp.Process(target=_run, args=(q, targets, m, s, mode)); p.start(); p.join(cap)
    if p.is_alive():
        p.terminate(); p.join(); return None
    return q.get()

def minsize(targets, m, mode, lo=0, hi=40, cap=120, log=None):
    """returns (L, U, status): L = proved lower bound (largest infeasible+1), U = smallest feasible found or None"""
    targets = list(targets)
    s = lo; L = lo
    while s <= hi:
        r = feasible(targets, m, s, mode, cap)
        if log: log(f"  s={s} -> {r}")
        if r is True: return (s, s)
        if r is None: return (L, None)
        L = s + 1; s += 1
    return (L, None)

def prep_targets(tts, m, mode):
    N, Mx = classes(tts, m)
    return sorted(N) if mode == 'b2' else sorted(Mx | {t for t in tts if False})
