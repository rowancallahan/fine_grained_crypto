#!/usr/bin/env python3
"""Exact NAND-only synthesis via SAT (Kojevnikov-Kulikov-Yaroslavtsev style, specialised to NAND).
Every gate = NAND(wj,wk), j<=k (j==k gives NOT). Inputs free; no constants (a constant costs 2 gates: NAND(x,NAND(x,x))).
Outputs may be any wire (gate or input), as in the repo's Circuit.  Size = number of gates.
usage: nandsat.py KIND n w s [maxsol]   KIND in {sort,check}; prints one JSON line."""
import sys, json, time, itertools
from pysat.solvers import Solver

def keyvals(x, n, w):
    ks = []
    for i in range(n):
        v = 0
        for j in range(w): v = 2*v + ((x >> (i*w+j)) & 1)
        ks.append(v)
    return ks

def targets(kind, n, w):
    N = n*w
    if kind == 'check':
        return [[int(keyvals(x,n,w) == sorted(keyvals(x,n,w))) for x in range(1<<N)]]
    T = [[0]*(1<<N) for _ in range(N)]
    for x in range(1<<N):
        ks = sorted(keyvals(x,n,w))
        for i in range(n):
            for j in range(w): T[i*w+j][x] = (ks[i] >> (w-1-j)) & 1
    return T

def build(kind, n, w, s):
    N = n*w; R = 1<<N; T = targets(kind,n,w); W = N+s
    inp = [[(x>>p)&1 for x in range(R)] for p in range(N)]
    cnt = itertools.count(1)
    X = {(i,t): next(cnt) for i in range(N,W) for t in range(R)}
    S = {(i,j,k): next(cnt) for i in range(N,W) for k in range(i) for j in range(k+1)}
    G = {(h,i): next(cnt) for h in range(len(T)) for i in range(W)}
    cl = []
    def lit(i, r, val):  # literal true iff wire i at row r == val; True/False constants for inputs
        if i < N: return inp[i][r] == val
        return X[i,r] if val else -X[i,r]
    for h,t in enumerate(T):
        cl.append([G[h,i] for i in range(W)])
        for i in range(W):
            for r in range(R):
                l = lit(i,r,t[r])
                if l is True: continue
                cl.append([-G[h,i]] + ([] if l is False else [l]))
    for i in range(N,W):
        sel = [S[i,j,k] for k in range(i) for j in range(k+1)]
        cl.append(sel)
        for a,b in itertools.combinations(sel,2): cl.append([-a,-b])
        for k in range(i):
            for j in range(k+1):
                sv = S[i,j,k]
                for r in range(R):
                    # out = NOT(xj AND xk)
                    # (xj=1,xk=1 -> out=0); (xj=0 -> out=1); (xk=0 -> out=1)
                    for (cond, outv) in (([(j,1),(k,1)],0), ([(j,0)],1), ([(k,0)],1)):
                        c = [-sv]; skip = False
                        for (wi,v) in cond:
                            l = lit(wi,r,v)       # true iff cond holds
                            if l is False: skip = True; break
                            if l is True: continue
                            c.append(-l)
                        if skip: continue
                        c.append(X[i,r] if outv else -X[i,r]); cl.append(c)
        use = [S[i2,j,k] for i2 in range(i+1,W) for k in range(i2) for j in range(k+1) if i in (j,k)]
        use += [G[h,i] for h in range(len(T))]
        cl.append(use)
    # symmetry: consecutive independent gates ordered by pair
    for i in range(N,W-1):
        for k in range(i):
            for j in range(k+1):
                for k2 in range(i):
                    for j2 in range(k2+1):
                        if (k2,j2) < (k,j): cl.append([-S[i,j,k], -S[i+1,j2,k2]])
    # every relevant input is read or is an output
    for p in range(N):
        dep = any(t[x] != t[x^(1<<p)] for t in T for x in range(R))
        if dep:
            cl.append([S[i,j,k] for i in range(N,W) for k in range(i) for j in range(k+1) if p in (j,k)]
                      + [G[h,p] for h in range(len(T))])
    return N, W, S, G, cl

def decode(m, N, W, S, G, T_h):
    gates = []
    for i in range(N,W):
        (j,k), = [(j,k) for k in range(i) for j in range(k+1) if S[i,j,k] in m]
        gates.append([j,k])
    outs = [[i for i in range(W) if G[h,i] in m][0] for h in range(T_h)]
    return gates, outs

def simulate(kind, n, w, gates, outs):
    """Exhaustive check against the spec (sorted keys ascending / check iff non-decreasing)."""
    N = n*w
    T = targets(kind,n,w)
    for x in range(1<<N):
        v = [(x>>p)&1 for p in range(N)]
        for j,k in gates: v.append(1 - (v[j] & v[k]))
        for h,o in enumerate(outs):
            if v[o] != T[h][x]: return False
    return True

def solve(kind, n, w, s, maxsol=1):
    N, W, S, G, cl = build(kind,n,w,s)
    nh = len(targets(kind,n,w))
    sol = Solver(name='cadical153', bootstrap_with=cl)
    sols = []
    while len(sols) < maxsol and sol.solve():
        m = set(l for l in sol.get_model() if l > 0)
        gates, outs = decode(m, N, W, S, G, nh)
        assert simulate(kind,n,w,gates,outs)
        sols.append({'gates': gates, 'outputs': outs})
        sol.add_clause([-S[N+gi,j,k] for gi,(j,k) in enumerate(gates)])
    return sols

if __name__ == '__main__':
    kind, n, w, s = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    maxsol = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    t0 = time.time()
    sols = solve(kind,n,w,s,maxsol)
    print(json.dumps({'kind':kind,'n':n,'w':w,'s':s,'result':'SAT' if sols else 'UNSAT',
                      'time':round(time.time()-t0,2),'sols':sols}), flush=True)
