"""Exact rank-identity model for the HYPMIN/RANKS4 search.
Variables (point p, bit t): bit 0 = x (last key's bit j), bits 1..n = y_i (bit j of other key i),
bits n+1..2n = e_i (top part of key i is all zero).  Other key i has prefix (h_i, y_i) with h_i = 1-e_i,
the last key has prefix (0, x).  Output rank r (0 = min) at bit j = low bit of the r-th smallest prefix
value (2*h + y); this is exactly out_r = o_r | (x & [#{i: e_i & ~y_i} = r]) with o_r = out_r|x=0.
NAND families S (K distinct non-atom members); drop = K - #distinct non-atom images under x:=0
(atoms of the residual: 0, 1, y_i, e_i).
usage: rankid.py n hyp K0 K1 D tmo [maxdeaths]
"""
import sys, time, threading
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def nvars(n): return 2 * n + 1
def bit(p, t): return (p >> t) & 1

def atoms(n):
    NV = nvars(n); P = 1 << NV
    A = {'0': [0]*P, '1': [1]*P, 'x': [bit(p, 0) for p in range(P)]}
    for t in range(1, n+1): A['y%d' % t] = [bit(p, t) for p in range(P)]
    for t in range(1, n+1): A['e%d' % t] = [bit(p, n+t) for p in range(P)]
    return A

def outputs(n):
    """out[r][p] for r = 0..n"""
    P = 1 << nvars(n); out = [[0]*P for _ in range(n+1)]
    for p in range(P):
        vals = [bit(p, 0)]                       # last key: prefix (0, x)
        for i in range(1, n+1):
            vals.append(2 * (1 - bit(p, n+i)) + bit(p, i))
        vals.sort()
        for r in range(n+1): out[r][p] = vals[r] & 1
    return out

def hyp_tables(n, name):
    O = outputs(n)
    sel = {'min': [0], 'min+2nd': [0, 1], 'min+max': [0, n], 'min+2nd+max': [0, 1, n], 'min+2nd+3rd': [0, 1, 2],
           'all': list(range(n+1)), 'max': [n], '2nd': [1]}[name]
    A = {tuple(v) for v in atoms(n).values()}
    req = []
    for r in sel:
        t = tuple(O[r])
        if t not in A and list(t) not in req: req.append(list(t))
    return req

def build(n, K, D, req, md=None):
    NV = nvars(n); P = 1 << NV; pool = IDPool(); cl = []
    A = atoms(n); names = list(A)
    f = lambda i, p: pool.id(('f', i, p))
    for i in range(K):
        cand = [('a', a) for a in names] + [('m', j) for j in range(i)]
        for side in 'ab':
            cl.append([pool.id(('s', side, i, c)) for c in range(len(cand))])
            for c1 in range(len(cand)):
                for c2 in range(c1+1, len(cand)): cl.append([-pool.id(('s', side, i, c1)), -pool.id(('s', side, i, c2))])
        for c1 in range(len(cand)):
            for c2 in range(c1):
                cl.append([-pool.id(('s','a',i,c1)), -pool.id(('s','b',i,c2))])
        for p in range(P):
            for c1 in range(len(cand)):
                for c2 in range(c1, len(cand)):
                    guard = [-pool.id(('s','a',i,c1)), -pool.id(('s','b',i,c2))]
                    ins = []
                    for c in (c1, c2):
                        w = cand[c]
                        ins.append(('const', A[w[1]][p]) if w[0] == 'a' else ('var', f(w[1], p)))
                    consts = [v for k, v in ins if k == 'const']
                    vars_ = [v for k, v in ins if k == 'var']
                    if 0 in consts: cl.append(guard + [f(i, p)]); continue
                    if not vars_: cl.append(guard + [-f(i, p)]); continue
                    cl.append(guard + [-f(i, p)] + [-v for v in set(vars_)])
                    for v in set(vars_): cl.append(guard + [f(i, p), v])
    na = len(names)
    for i in range(K-1):
        for cj in range(na, na+i):
            for ck in range(0, cj):
                if ck < na and cj < na: continue
                cl.append([-pool.id(('s','b',i,cj)), -pool.id(('s','b',i+1,ck))])
    for i in range(K):
        for a in names:
            u = [pool.id(('ua', i, a, p)) for p in range(P)]
            for p in range(P): cl.append([-u[p], f(i, p) if A[a][p] == 0 else -f(i, p)])
            cl.append(u)
        for j in range(i):
            u = [pool.id(('uu', i, j, p)) for p in range(P)]
            for p in range(P):
                cl.append([-u[p], f(i, p), f(j, p)]); cl.append([-u[p], -f(i, p), -f(j, p)])
            cl.append(u)
    for ti, T in enumerate(req):
        ids = []
        for i in range(K):
            e = pool.id(('req', ti, i)); ids.append(e)
            for p in range(P): cl.append([-e, f(i, p) if T[p] else -f(i, p)])
        cl.append(ids)
    for i in range(K):     # WLOG: every member is used or required
        row = []
        for k in range(i+1, K):
            c = na + i
            row += [pool.id(('s', 'a', k, c)), pool.id(('s', 'b', k, c))]
        for ti in range(len(req)): row.append(pool.id(('req', ti, i)))
        cl.append(row)
    ev = [p for p in range(P) if bit(p, 0) == 0]
    RA = {a: [A[a][p] for p in ev] for a in names}
    RA['x'] = [0]*len(ev)
    first = []; dead = []
    for i in range(K):
        row = []; ras = []
        for a, tab in RA.items():
            at = pool.id(('ra', i, a)); row.append(at); ras.append(at)
            for q, p in enumerate(ev): cl.append([-at, f(i, p) if tab[q] else -f(i, p)])
            cl.append([at] + [(f(i, p) if not tab[q] else -f(i, p)) for q, p in enumerate(ev)])
        d = pool.id(('dead', i)); dead.append(d)
        for r in ras: cl.append([-r, d])
        cl.append([-d] + ras)
        for j in range(i):
            e = pool.id(('eq', i, j)); row.append(e)
            for p in ev:
                cl.append([-e, -f(i, p), f(j, p)]); cl.append([-e, f(i, p), -f(j, p)])
            ds = []
            for p in ev:
                dd = pool.id(('dd', i, j, p)); ds.append(dd)
                cl.append([-dd, f(i, p), f(j, p)]); cl.append([-dd, -f(i, p), -f(j, p)])
            cl.append([e] + ds)
        fi = pool.id(('first', i)); first.append(fi)
        for r in row: cl.append([-fi, -r])
        cl.append([fi] + row)
    need = K - D
    if need > K: cl.append([])
    elif need > 0:
        cl += CardEnc.atleast(lits=first, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses
    if md is not None:
        cl += CardEnc.atmost(lits=dead, bound=md, vpool=pool, encoding=EncType.seqcounter).clauses
    return cl, pool, f

def solve(n, K, D, req, tmo=100, md=None):
    cl, pool, f = build(n, K, D, req, md)
    if [] in cl: return 'UNSAT', None
    s = Glucose4(bootstrap_with=cl)
    t = threading.Timer(tmo, lambda: s.interrupt()); t.start()
    r = s.solve_limited(expect_interrupt=True); t.cancel()
    if r is None: s.delete(); return 'TIMEOUT', None
    if not r: s.delete(); return 'UNSAT', None
    m = set(l for l in s.get_model() if l > 0); P = 1 << nvars(n)
    tabs = [[1 if f(i, p) in m else 0 for p in range(P)] for i in range(K)]
    s.delete(); return 'SAT', tabs

def drop_of(n, tabs):
    P = 1 << nvars(n); A = atoms(n)
    ev = [p for p in range(P) if bit(p, 0) == 0]
    at = {tuple(A[a][p] for p in ev) for a in A if a != 'x'} | {tuple([0]*len(ev))}
    img = {tuple(t[p] for p in ev) for t in tabs} - at
    return len(tabs) - len(img)

if __name__ == '__main__':
    n, hyp, K0, K1, D, tmo = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    md = int(sys.argv[7]) if len(sys.argv) > 7 else None
    req = hyp_tables(n, hyp)
    print(hyp, 'n=%d' % n, 'required non-atom outputs:', len(req), flush=True)
    for K in range(K0, K1+1):
        t0 = time.time(); st, tabs = solve(n, K, D, req, tmo, md)
        print(hyp, 'n=%d K=%d drop<=%d%s' % (n, K, D, '' if md is None else ' deaths<=%d' % md), st, '%.0fs' % (time.time()-t0), flush=True)
        if st == 'SAT':
            print('  real drop', drop_of(n, tabs), flush=True)
            open('fam_%s_n%d_K%d_d%d.txt' % (hyp.replace('+', '_'), n, K, D), 'w').write('\n'.join(''.join(map(str, t)) for t in tabs))
