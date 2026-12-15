"""Exact multiplicative complexity (AND count; XOR/NOT free) by SAT.
usage: python mc.py {check|sort} n w k   -> prints SAT/UNSAT
Run under `timeout 118`. Keys: n keys of w bits, bit 0 = MSB, key i bits x[i*w+b].
checker = [k_0<=k_1<=...<=k_{n-1}]; sorter outputs ascending sorted keys (n*w bits)."""
import sys, itertools
from pysat.solvers import Cadical153

def key(x, n, w, i):
    v = 0
    for b in range(w): v = v*2 + ((x >> (i*w+b)) & 1)
    return v

def targets(kind, n, w):
    N = n*w; T = []
    for x in range(1 << N):
        ks = [key(x, n, w, i) for i in range(n)]
        if kind == 'check': T.append([int(all(ks[i] <= ks[i+1] for i in range(n-1)))])
        else:
            s = sorted(ks); o = []
            for v in s: o += [(v >> (w-1-b)) & 1 for b in range(w)]
            T.append(o)
    return T

def solve(kind, n, w, k):
    N = n*w; P = 1 << N; T = targets(kind, n, w); m = len(T[0])
    nv = [0]
    def new(): nv[0] += 1; return nv[0]
    cl = []
    def xor_chain(terms):  # terms: list of (coefvar, const bit or var value); returns var = XOR of coef&val
        acc = None
        for c, val in terms:
            if val is False: continue
            if val is True: t = c
            else:
                t = new(); cl.extend([[-t, c], [-t, val], [t, -c, -val]])
            if acc is None: acc = t
            else:
                z = new(); cl.extend([[-z, acc, t], [-z, -acc, -t], [z, -acc, t], [z, acc, -t]]); acc = z
        return acc
    def affine(cs, vals, x):  # cs: coef vars [const, x_0..x_{N-1}, g_1..], vals: values at point
        terms = [(cs[0], True)] + [(cs[1+i], bool((x >> i) & 1)) for i in range(N)] + [(cs[1+N+j], vals[j]) for j in range(len(vals))]
        return xor_chain(terms)
    L = [[new() for _ in range(1+N+j)] for j in range(k)]
    R = [[new() for _ in range(1+N+j)] for j in range(k)]
    O = [[new() for _ in range(1+N+k)] for _ in range(m)]
    # symmetry: L index lexicographically >= R index for gate j (weak): skip
    for x in range(P):
        g = []
        for j in range(k):
            l = affine(L[j], g, x); r = affine(R[j], g, x); gv = new()
            cl.extend([[-gv, l], [-gv, r], [gv, -l, -r]]); g.append(gv)
        for t in range(m):
            o = affine(O[t], g, x)
            cl.append([o] if T[x][t] else [-o])
    s = Cadical153(bootstrap_with=cl)
    return s.solve()

if __name__ == '__main__':
    kind, n, w, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    print(kind, n, w, k, 'SAT' if solve(kind, n, w, k) else 'UNSAT', flush=True)
