#!/usr/bin/env python3
"""Exact B2 circuit synthesis via SAT (Kojevnikov-Kulikov-Yaroslavtsev / Knuth normal-form encoding).
usage: satcube.py (env CUBE=j,k forces gate N to read inputs j,k; -1,-1 = none) KIND n w s [solver(cadical153|kissat|...)] [extra(0|1|2)]   KIND in {sort,check};  prints SAT + circuit JSON, or UNSAT."""
import sys, json, time, itertools
from pysat.solvers import Solver
KISSAT = None

def keyvals(x, n, w):
    # x: input index (bit p of the input = (x>>p)&1 ; position p = i*w+j, j=0 MSB)
    ks = []
    for i in range(n):
        v = 0
        for j in range(w):
            v = 2*v + ((x >> (i*w+j)) & 1)
        ks.append(v)
    return ks

def targets(kind, n, w):
    N = n*w
    if kind == 'check':
        T = [[int(keyvals(x,n,w) == sorted(keyvals(x,n,w))) for x in range(1<<N)]]
    else:
        T = [[0]*(1<<N) for _ in range(N)]
        for x in range(1<<N):
            ks = sorted(keyvals(x,n,w))
            for i in range(n):
                for j in range(w):
                    T[i*w+j][x] = (ks[i] >> (w-1-j)) & 1
    return T

def solve(kind, n, w, s, solver='cadical153', extra=0):
    N = n*w; R = 1<<N
    T = targets(kind, n, w)
    comp = [t[0] for t in T]                       # complement outputs that are 1 on all-zero input
    Tn = [[b ^ c for b in t] for t, c in zip(T, comp)]
    inp = [[(x >> p) & 1 for x in range(R)] for p in range(N)]
    W = N + s
    cnt = itertools.count(1)
    X = {(i,t): next(cnt) for i in range(N, W) for t in range(1, R)}
    S = {(i,j,k): next(cnt) for i in range(N, W) for k in range(i) for j in range(k)}
    F = {(i,p,q): next(cnt) for i in range(N, W) for (p,q) in ((0,1),(1,0),(1,1))}
    G = {}
    cl = []
    for h, t in enumerate(Tn):
        opts = []
        for i in range(W):
            if i < N:
                if inp[i] == t:
                    assert not comp[h]
                    G[h,i] = next(cnt); opts.append(G[h,i])
            else:
                G[h,i] = next(cnt); opts.append(G[h,i])
                for r in range(1, R):
                    cl.append([-G[h,i], X[i,r] if t[r] else -X[i,r]])
        cl.append(opts)
    def xl(i, r, val):
        """literal list asserting wire i at row r != val  (empty if const false, None if const true)"""
        if i < N:
            return [] if inp[i][r] == val else None
        return [-X[i,r]] if val else [X[i,r]]
    for i in range(N, W):
        sel = [S[i,j,k] for k in range(i) for j in range(k)]
        cl.append(sel)
        for a, b in itertools.combinations(sel, 2):
            cl.append([-a, -b])
        # non-degenerate normal ops: exclude 000 (const), 011 (=q), 101 (=p)  [order f01,f10,f11]
        f01, f10, f11 = F[i,0,1], F[i,1,0], F[i,1,1]
        cl.append([f01, f10, f11]); cl.append([f01, -f10, -f11]); cl.append([-f01, f10, -f11])
        for k in range(i):
            for j in range(k):
                sv = S[i,j,k]
                for r in range(1, R):
                    for a in (0,1):
                        for b in (0,1):
                            for c in (0,1):
                                lj = xl(j, r, b); lk = xl(k, r, c)
                                if lj is None or lk is None: continue
                                c0 = [-sv] + xl(i, r, a) + lj + lk
                                if (b, c) == (0, 0):
                                    if a == 0: continue
                                    cl.append(c0)
                                else:
                                    cl.append(c0 + [-F[i,b,c] if a == 0 else F[i,b,c]])
        # every gate is used
        use = [S[i2,j,k] for i2 in range(i+1, W) for k in range(i2) for j in range(k) if i in (j,k)]
        use += [G[h,i] for h in range(len(Tn))]
        cl.append(use)
    # symmetry breaking: consecutive independent gates in colex order of input pairs
    for i in range(N, W-1):
        for k in range(i):
            for j in range(k):
                for k2 in range(i):
                    for j2 in range(k2):
                        if (k2, j2) < (k, j):
                            cl.append([-S[i,j,k], -S[i+1,j2,k2]])
                # same pair: strictly increasing op code
                for fa in range(8):
                    for fb in range(8):
                        if fa >= fb:
                            c0 = [-S[i,j,k], -S[i+1,j,k]]
                            for bit, pq in enumerate(((0,1),(1,0),(1,1))):
                                c0.append(-F[i,*pq] if (fa>>bit)&1 else F[i,*pq])
                                c0.append(-F[i+1,*pq] if (fb>>bit)&1 else F[i+1,*pq])
                            cl.append(c0)
    if extra >= 1:
        # (E1) every input the targets depend on is read by some gate (or is itself an output wire)
        for p in range(N):
            dep = any(t[x] != t[x ^ (1 << p)] for t in Tn for x in range(R))
            if dep:
                cl.append([S[i,j,k] for i in range(N, W) for k in range(i) for j in range(k) if p in (j,k)]
                          + [G[h,p] for h in range(len(Tn)) if (h,p) in G])
    if extra >= 2:
        # (E2) Knuth: if gate i reads (j,k), no later gate reads (j,i) or (k,i)
        #      (such a gate is a function of (x_j,x_k) and can be rewired, shrinking its cone)
        for i in range(N, W):
            for k in range(i):
                for j in range(k):
                    for i2 in range(i+1, W):
                        cl.append([-S[i,j,k], -S[i2,j,i]]); cl.append([-S[i,j,k], -S[i2,k,i]])
    import os
    cj,ck=map(int,os.environ['CUBE'].split(','))
    if cj>=0: cl.append([S[N,cj,ck]])
    nv = next(cnt) - 1
    t0 = time.time()
    if solver == 'kissat':
        import subprocess, os, tempfile
        fn = tempfile.mktemp(suffix='.cnf', dir='.')
        with open(fn, 'w') as f:
            f.write('p cnf %d %d\n' % (nv, len(cl)))
            f.write('\n'.join(' '.join(map(str, c)) + ' 0' for c in cl) + '\n')
        try:
            r = subprocess.run([KISSAT, '-q', fn], capture_output=True, text=True)
        finally:
            os.unlink(fn)
        dt = time.time() - t0
        if r.returncode == 20: return None, dt
        assert r.returncode == 10, r.returncode
        m = set()
        for ln in r.stdout.splitlines():
            if ln.startswith('v'):
                m.update(int(t) for t in ln.split()[1:] if int(t) > 0)
    else:
        sol = Solver(name=solver, bootstrap_with=cl)
        ok = sol.solve()
        dt = time.time() - t0
        if not ok:
            return None, dt
        m = set(l for l in sol.get_model() if l > 0)
    gates = []
    for i in range(N, W):
        (j, k), = [(j,k) for k in range(i) for j in range(k) if S[i,j,k] in m]
        tt = [0, int(F[i,0,1] in m), int(F[i,1,0] in m), int(F[i,1,1] in m)]   # index 2*xj + xk
        gates.append([j, k, tt])
    outs = []
    for h in range(len(Tn)):
        outs.append([i for i in range(W) if (h,i) in G and G[h,i] in m][0])
    # un-normalise: complement the gates feeding complemented outputs
    flip = set(o for o, c in zip(outs, comp) if c)
    assert not (flip & set(o for o, c in zip(outs, comp) if not c))
    for gi, g in enumerate(gates):
        j, k, tt = g
        nt = [0]*4
        for b in (0,1):
            for c in (0,1):
                v = tt[2*(b ^ (j in flip)) + (c ^ (k in flip))]
                nt[2*b+c] = v ^ ((N+gi) in flip)
        g[2] = nt
    return {'kind': kind, 'n': n, 'w': w, 'size': s, 'gates': gates, 'outputs': outs}, dt

if __name__ == '__main__':
    kind, n, w, s = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    solver = sys.argv[5] if len(sys.argv) > 5 else 'cadical153'
    extra = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    c, dt = solve(kind, n, w, s, solver, extra)
    print(json.dumps({'kind': kind, 'n': n, 'w': w, 's': s, 'result': 'SAT' if c else 'UNSAT',
                      'time': round(dt, 2), 'solver': solver, 'extra': extra, 'circuit': c}), flush=True)
