#!/usr/bin/env python3
"""Generic exact B2 synthesis with don't-cares. synth(nin, rows, s): rows = list of (inputbits tuple, outputs tuple with None = dont care).
Gates: any of 16 2-input functions (no normalisation). Returns gates [(j,k,tt4)] and output wire ids, or None/'unk'."""
import itertools, time, threading
from pysat.solvers import Solver
def _synth(nin, rows, s, solver='cadical153', notdep=None):
    nout = len(rows[0][1]); R = len(rows)
    cnt = itertools.count(1)
    W = nin + s
    val = {}  # (wire,row)
    for i in range(nin, W):
        for r in range(R): val[i,r] = next(cnt)
    S = {(i,j,k): next(cnt) for i in range(nin, W) for k in range(i) for j in range(k)}
    F = {(i,b,c): next(cnt) for i in range(nin, W) for b in (0,1) for c in (0,1)}
    G = {(h,i): next(cnt) for h in range(nout) for i in range(W)}
    cl = []
    def lit(i, r, v):  # literal true iff wire i at row r == v ; returns ('c',bool) or int
        if i < nin: return ('c', rows[r][0][i] == v)
        return val[i,r] if v else -val[i,r]
    for h in range(nout):
        cl.append([G[h,i] for i in range(W)])
        for i in range(W):
            for r in range(R):
                t = rows[r][1][h]
                if t is None: continue
                l = lit(i, r, t)
                if isinstance(l, tuple):
                    if not l[1]: cl.append([-G[h,i]])
                else: cl.append([-G[h,i], l])
    for i in range(nin, W):
        sel = [S[i,j,k] for k in range(i) for j in range(k)]
        cl.append(sel)
        for a,b in itertools.combinations(sel,2): cl.append([-a,-b])
        for k in range(i):
            for j in range(k):
                for r in range(R):
                    for b in (0,1):
                        for c in (0,1):
                            for a in (0,1):
                                c0 = [-S[i,j,k]]
                                ok = True
                                for (w_, v_) in ((j,b),(k,c)):
                                    l = lit(w_, r, v_)
                                    if isinstance(l, tuple):
                                        if not l[1]: ok = False
                                    else: c0.append(-l)
                                if not ok: continue
                                # if wj=b, wk=c then wire i = F[i,b,c]
                                c0.append(-F[i,b,c] if a else F[i,b,c])
                                c0.append(val[i,r] if a else -val[i,r])
                                cl.append(c0)
        use = [S[i2,j,k] for i2 in range(i+1,W) for k in range(i2) for j in range(k) if i in (j,k)] + [G[h,i] for h in range(nout)]
        cl.append(use)
    # sym: gates in order of (k,j)? simple: consecutive independent gates ordered
    for i in range(nin, W-1):
        for k in range(i):
            for j in range(k):
                for k2 in range(i):
                    for j2 in range(k2):
                        if (k2,j2) < (k,j): cl.append([-S[i,j,k], -S[i+1,j2,k2]])
    if notdep:   # (out h, input p): output h must not depend structurally on input p
        h, p = notdep
        T = {i: next(cnt) for i in range(nin, W)}
        for i in range(nin, W):
            for k in range(i):
                for j in range(k):
                    for x in (j,k):
                        if x == p: cl.append([-S[i,j,k], T[i]])
                        elif x >= nin: cl.append([-S[i,j,k], -T[x], T[i]])
            cl.append([-G[h,i], -T[i]])
        cl.append([-G[h,p]] if p < nin and False else [-G[h,p]]) if (h,p) in G else None
    Sol = Solver(name=solver, bootstrap_with=cl)
    if not Sol.solve(): return None
    m = set(l for l in Sol.get_model() if l > 0)
    gates = []
    for i in range(nin, W):
        (j,k), = [(j,k) for k in range(i) for j in range(k) if S[i,j,k] in m]
        gates.append((j,k,[int(F[i,b,c] in m) for b in (0,1) for c in (0,1)]))
    outs = [[i for i in range(W) if G[h,i] in m][0] for h in range(nout)]
    return gates, outs

def _w(q, nin, rows, s, nd):
    q.put(_synth(nin, rows, s, notdep=nd))
def synth(nin, rows, s, tlim=120, notdep=None):
    import multiprocessing as mp
    q = mp.Queue(); p = mp.Process(target=_w, args=(q, nin, rows, s, notdep)); p.start()
    try: r = q.get(timeout=tlim)
    except Exception: r = 'unk'
    p.kill(); p.join(); return r

def evalc(nin, gates, outs, x):
    v = list(x)
    for j,k,tt in gates: v.append(tt[2*v[j]+v[k]])
    return [v[o] for o in outs]
