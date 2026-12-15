#!/usr/bin/env python3
"""Exact synthesis of MAX(n,w) by SAT, bases B2 (all 16 binary ops, gates all count) and NAND.
MAX(n,w): n keys of w bits, key i bit j at input i*w+j (bit 0 = MSB); w outputs = bits of max key (MSB first).
usage: maxsat.py BASIS n w s [timeout_s]   BASIS in {b2,nand}; prints one JSON line.
Encoding: per gate k selectors sa[k][a], sb[k][b] (a<b for b2, a<=b for nand), per-row left/right value vars,
op truth table (b2: 4 free bits; normalisation: every wire is 0 on the all-zero input since max(0..0)=0, so f(0,0)=0,
and degenerate ops are excluded - both are WLOG for minimum circuits), every gate used, colex symmetry breaking."""
import sys, json, time, itertools, multiprocessing as mp
from pysat.solvers import Solver

def keyvals(x, n, w):
    return [sum(((x >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]

def targets(n, w):
    N = n*w
    T = [[0]*(1 << N) for _ in range(w)]
    for x in range(1 << N):
        m = max(keyvals(x, n, w))
        for j in range(w): T[j][x] = (m >> (w-1-j)) & 1
    return T

class Inst:
    """Incremental CEGAR instance: structural clauses fixed, truth-table rows added on demand."""
    def __init__(self, basis, n, w, s, solver='cadical153'):
        self.basis, self.n, self.w, self.s = basis, n, w, s
        N = self.N = n*w; W = self.W = N+s
        self.cnt = itertools.count(1); nv = lambda: next(self.cnt)
        self.SA = {(k, a): nv() for k in range(N, W) for a in range(k)}
        self.SB = {(k, b): nv() for k in range(N, W) for b in range(k)}
        self.G = {(h, i): nv() for h in range(w) for i in range(W)}
        self.F = {(k, v): nv() for k in range(N, W) for v in range(4)}
        self.rows = set(); self.X = {}; self.L = {}; self.R = {}
        SA, SB, F, G = self.SA, self.SB, self.F, self.G
        cl = []
        for h in range(w):
            cl.append([G[h, i] for i in range(W)])
            for i1, i2 in itertools.combinations(range(W), 2): cl.append([-G[h, i1], -G[h, i2]])
        for k in range(N, W):
            cl.append([SA[k, a] for a in range(k)]); cl.append([SB[k, b] for b in range(k)])
            for a, b in itertools.combinations([SA[k, a] for a in range(k)], 2): cl.append([-a, -b])
            for a, b in itertools.combinations([SB[k, a] for a in range(k)], 2): cl.append([-a, -b])
            for a in range(k):
                for b in range(k):
                    if (basis == 'b2' and b <= a) or (basis == 'nand' and b < a): cl.append([-SA[k, a], -SB[k, b]])
            if basis == 'nand':
                for v, o in enumerate((1, 1, 1, 0)): cl.append([F[k, v] if o else -F[k, v]])
            else:
                cl.append([-F[k, 0]])
                f00, f01, f10, f11 = (F[k, i] for i in range(4))
                cl += [[f10, f11, f01], [f10, -f11, -f01], [f01, f11, f10], [f01, -f11, -f10]]
            use = [G[h, k] for h in range(w)] + [SA[k2, k] for k2 in range(k+1, W)] + [SB[k2, k] for k2 in range(k+1, W)]
            cl.append(use)
        for k in range(N, W-1):
            esc = [SA[k+1, k], SB[k+1, k]]
            for b in range(k):
                for b2 in range(b): cl.append(esc + [-SB[k, b], -SB[k+1, b2]])
            for b in range(k):
                for a in range(k):
                    for a2 in range(a): cl.append(esc + [-SB[k, b], -SA[k, a], -SB[k+1, b], -SA[k+1, a2]])
        for p in range(N):
            cl.append([SA[k, p] for k in range(N, W)] + [SB[k, p] for k in range(N, W)])
        self.sol = Solver(name=solver, bootstrap_with=cl)
    def add_row(self, r):
        if r in self.rows: return
        self.rows.add(r); N, W, w = self.N, self.W, self.w
        nv = lambda: next(self.cnt); SA, SB, F, G = self.SA, self.SB, self.F, self.G
        out = [(r >> 0) & 1]  # placeholder
        m = max(keyvals(r, self.n, w)); tgt = [(m >> (w-1-j)) & 1 for j in range(w)]
        cl = []
        for k in range(N, W):
            self.X[k, r] = nv(); self.L[k, r] = nv(); self.R[k, r] = nv()
        X, L, R = self.X, self.L, self.R
        for h in range(w):
            for i in range(W):
                if i < N:
                    if ((r >> i) & 1) != tgt[h]: cl.append([-G[h, i]])
                else: cl.append([-G[h, i], X[i, r] if tgt[h] else -X[i, r]])
        for k in range(N, W):
            for a in range(k):
                if a < N:
                    v = (r >> a) & 1
                    cl.append([-SA[k, a], L[k, r] if v else -L[k, r]]); cl.append([-SB[k, a], R[k, r] if v else -R[k, r]])
                else:
                    cl += [[-SA[k, a], -X[a, r], L[k, r]], [-SA[k, a], X[a, r], -L[k, r]],
                           [-SB[k, a], -X[a, r], R[k, r]], [-SB[k, a], X[a, r], -R[k, r]]]
            for va in (0, 1):
                for vb in (0, 1):
                    base = [(-L[k, r] if va else L[k, r]), (-R[k, r] if vb else R[k, r])]
                    f = F[k, 2*va+vb]
                    cl += [base + [-f, X[k, r]], base + [f, -X[k, r]]]
        for c in cl: self.sol.add_clause(c)
    def solve(self):
        m = self.sol.get_model() if self.sol.solve() else None
        if m is None: return None
        ms = set(l for l in m if l > 0)
        return decode(self.basis, ms, self.N, self.W, (self.SA, self.SB, self.F, self.G), self.w)

def failing(n, w, gates, outs, T=None, limit=8):
    N = n*w; bad = []
    for x in range(1 << N):
        v = [(x >> p) & 1 for p in range(N)]
        for a, b, op in gates: v.append(op[2*v[a]+v[b]])
        m = max(keyvals(x, n, w))
        if [v[o] for o in outs] != [(m >> (w-1-j)) & 1 for j in range(w)]:
            bad.append(x)
    return bad

def cegar(basis, n, w, s):
    import random
    inst = Inst(basis, n, w, s); N = n*w; rnd = random.Random(1)
    for r in rnd.sample(range(1 << N), min(1 << N, 3*N)): inst.add_row(r)
    while True:
        res = inst.solve()
        if res is None: return None
        gates, outs = res
        bad = failing(n, w, gates, outs)
        if not bad: return {'gates': gates, 'outputs': outs, 'rows': len(inst.rows)}
        for r in rnd.sample(bad, min(len(bad), 4)): inst.add_row(r)

def decode(basis, m, N, W, h, w):
    SA, SB, F, G = h; gates = []
    for k in range(N, W):
        a = [x for x in range(k) if SA[k, x] in m][0]; b = [x for x in range(k) if SB[k, x] in m][0]
        op = [int(F[k, v] in m) for v in range(4)]
        gates.append([a, b, op])
    outs = [[i for i in range(W) if G[hh, i] in m][0] for hh in range(w)]
    return gates, outs

def simulate(n, w, gates, outs):
    N = n*w; T = targets(n, w)
    for x in range(1 << N):
        v = [(x >> p) & 1 for p in range(N)]
        for a, b, op in gates: v.append(op[2*v[a]+v[b]])
        for h, o in enumerate(outs):
            if v[o] != T[h][x]: return False
    return True

def _work(q, basis, n, w, s):
    r = cegar(basis, n, w, s)
    if r: assert simulate(n, w, r['gates'], r['outputs'])
    q.put(r)

def run(basis, n, w, s, timeout):
    t0 = time.time(); q = mp.Queue(); p = mp.Process(target=_work, args=(q, basis, n, w, s)); p.start()
    try: r = q.get(timeout=timeout); res = 'UNSAT' if r is None else 'SAT'
    except Exception: r = None; res = 'TIMEOUT'; p.terminate()
    p.join(1)
    return {'basis': basis, 'n': n, 'w': w, 's': s, 'result': res, 'time': round(time.time()-t0, 1), 'circuit': r}

if __name__ == '__main__':
    basis, n, w, s = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    to = float(sys.argv[5]) if len(sys.argv) > 5 else 120
    print(json.dumps(run(basis, n, w, s, to)), flush=True)
