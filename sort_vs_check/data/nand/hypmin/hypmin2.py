"""SAT search: NSL families over x,y_1..y_n (w=1 bit-j column), minimise drop
= M(S) - M(S|x:=0) under hypothesis sets built from sorter semantics.
usage: python3 hypmin.py n Kmax timeout  (prints table)"""
import sys, itertools, threading
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def thr(n, r):  # T_r over (x,y1..yn): at least r ones; point p: bit0 = x, bit t = y_t
    return [1 if bin(p).count('1') >= r else 0 for p in range(1 << (n + 1))]

NV = 6      # number of variables; bits 0,1 are the removed key (x0,x1), rest other keys
def atoms(n):
    P = 1 << NV
    A = {'0': [0]*P, '1': [1]*P}
    for t in range(NV): A['v%d' % t] = [(p >> t) & 1 for p in range(P)]
    return A

def build(n, K, D, req, extra=None, prune=True, strict=False):
    """req: list of target tables that must be members. extra: 'fres' = some member f with
    f|rho = AND(y) (residual min).  D: drop <= D."""
    P = 1 << NV; pool = IDPool(); cl = []
    A = atoms(n); names = list(A)
    f = lambda i, p: pool.id(('f', i, p))
    # wire list: atoms then members; gate i picks inputs among atoms + members<i
    def wire_val(w, p):  # w: ('a',name) or ('m',i)
        return ('const', A[w[1]][p]) if w[0] == 'a' else ('var', f(w[1], p))
    for i in range(K):
        cand = [('a', a) for a in names] + [('m', j) for j in range(i)]
        for side in 'ab':
            cl.append([pool.id(('s', side, i, c)) for c in range(len(cand))])
            for c1 in range(len(cand)):
                for c2 in range(c1+1, len(cand)): cl.append([-pool.id(('s', side, i, c1)), -pool.id(('s', side, i, c2))])
        # symmetry: index(a) <= index(b)
        for c1 in range(len(cand)):
            for c2 in range(c1):
                cl.append([-pool.id(('s','a',i,c1)), -pool.id(('s','b',i,c2))])
        for p in range(P):
            for c1 in range(len(cand)):
                for c2 in range(c1, len(cand)):
                    guard = [-pool.id(('s','a',i,c1)), -pool.id(('s','b',i,c2))]
                    ins = []
                    ok = True
                    for c in (c1, c2):
                        kind, v = wire_val(cand[c], p)
                        ins.append((kind, v))
                    # out = NAND(in1,in2)
                    consts = [v for k, v in ins if k == 'const']
                    vars_ = [v for k, v in ins if k == 'var']
                    if 0 in consts:   # out=1
                        cl.append(guard + [f(i, p)]); continue
                    # remaining inputs all 1 or vars: out = not(and(vars))
                    if not vars_:
                        cl.append(guard + [-f(i, p)]); continue
                    cl.append(guard + [-f(i, p)] + [-v for v in set(vars_)])
                    for v in set(vars_): cl.append(guard + [f(i, p), v])
    if prune:   # canonical topological order: max member-input index nondecreasing in gate index
        na = len(names)
        for i in range(K-1):
            for cj in range(na, na+i):          # gate i's b input is member cj-na
                for ck in range(0, cj):         # gate i+1's b input is lower (atom or member)
                    if ck < na and cj < na: continue
                    cl.append([-pool.id(('s','b',i,cj)), -pool.id(('s','b',i+1,ck))])
    # distinct, nonatom
    for i in range(K):
        for a in names:
            u = [pool.id(('ua', i, a, p)) for p in range(P)]
            for p in range(P):
                # u => differs
                cl.append([-u[p], f(i, p) if A[a][p] == 0 else -f(i, p)])
            cl.append(u)
        for j in range(i):
            u = [pool.id(('uu', i, j, p)) for p in range(P)]
            for p in range(P):
                cl.append([-u[p], f(i, p), f(j, p)]); cl.append([-u[p], -f(i, p), -f(j, p)])
            cl.append(u)
    # required members
    for ti, T in enumerate(req):
        ids = []
        for i in range(K):
            e = pool.id(('req', ti, i)); ids.append(e)
            for p in range(P): cl.append([-e, f(i, p) if T[p] else -f(i, p)])
        cl.append(ids)
    if prune:   # WLOG: every member is used by a later gate, or required / mo / witness (removing an unused one never raises drop)
        for i in range(K):
            row = []
            for k in range(i+1, K):
                c = len([1 for _ in atoms(n)]) + i
                row += [pool.id(('s', 'a', k, c)), pool.id(('s', 'b', k, c))]
            for ti in range(len(req)): row.append(pool.id(('req', ti, i)))
            if extra == 'fres': row.append(pool.id(('fres', i)))
            cl.append(row)
    # restriction x:=0: points p even. r_i(p) = f(i,p)
    ev = [p for p in range(P) if p & 3 == 0]
    RA = {a: [A[a][p] for p in ev] for a in names}
    RA['v0'] = [0]*len(ev); RA['v1'] = [0]*len(ev)
    first = []
    for i in range(K):
        row = []
        for a, tab in RA.items():
            at = pool.id(('ra', i, a)); row.append(at)
            for q, p in enumerate(ev): cl.append([-at, f(i, p) if tab[q] else -f(i, p)])
            cl.append([at] + [(f(i, p) if not tab[q] else -f(i, p)) for q, p in enumerate(ev)])
        for j in range(i):
            e = pool.id(('eq', i, j)); row.append(e)
            ds = []
            for p in ev:
                cl.append([-e, -f(i, p), f(j, p)]); cl.append([-e, f(i, p), -f(j, p)])
                d = pool.id(('dd', i, j, p)); ds.append(d)
                cl.append([-d, f(i, p), f(j, p)]); cl.append([-d, -f(i, p), -f(j, p)])
            cl.append([e] + ds)
        fi = pool.id(('first', i)); first.append(fi)
        if strict:   # count members whose image is NOT an atom (merges ignored): deaths = K - #nonatom
            for r in row[:len(RA)]: cl.append([-fi, -r])
            cl.append([fi] + row[:len(RA)])
        else:
            for r in row: cl.append([-fi, -r])
            cl.append([fi] + row)
    # fres: some member whose restriction equals AND(y)
    if extra == 'fres':
        tab = [1 if all((p >> t) & 1 for t in range(1, n+1)) else 0 for p in ev]
        ids = []
        for i in range(K):
            e = pool.id(('fres', i)); ids.append(e)
            for p in ev: cl.append([-e, f(i, p) if tab[ev.index(p)] else -f(i, p)])
        cl.append(ids)
    # drop <= D  <=>  #first >= K-D
    need = K - D
    if need > K: cl.append([])
    elif need > 0:
        enc = CardEnc.atleast(lits=first, bound=need, vpool=pool, encoding=EncType.seqcounter)
        cl += enc.clauses
    return cl, pool, f

def solve(n, K, D, req, extra=None, tmo=100, **kw):
    cl, pool, f = build(n, K, D, req, extra, **kw)
    if [] in cl: return 'UNSAT', None
    s = Glucose4(bootstrap_with=cl)
    t = threading.Timer(tmo, lambda: s.interrupt()); t.start()
    r = s.solve_limited(expect_interrupt=True); t.cancel()
    if r is None: s.delete(); return 'TIMEOUT', None
    if not r: s.delete(); return 'UNSAT', None
    m = set(l for l in s.get_model() if l > 0); P = 1 << NV
    tabs = [[1 if f(i, p) in m else 0 for p in range(P)] for i in range(K)]
    s.delete(); return 'SAT', tabs

def drop_of(n, tabs):
    P = 1 << NV; A = atoms(n)
    ev = [p for p in range(P) if p & 3 == 0]
    at = {tuple(A[a][p] for p in ev) for a in A if a not in ('v0','v1')} | {tuple([0]*len(ev))}
    img = {tuple(t[p] for p in ev) for t in tabs} - at
    return len(tabs) - len(img)

def sorter_outputs(n):
    """n+1 keys, 2 bits each; key0 = (v1 hi, v0 lo)?? key j bits: hi=v(2j+1), lo=v(2j). returns list of blocks (hi,lo) ascending"""
    P = 1 << NV; blocks = [([], []) for _ in range(n+1)]
    for p in range(P):
        keys = sorted(2*((p >> (2*j+1)) & 1) + ((p >> (2*j)) & 1) for j in range(n+1))
        for r, k in enumerate(keys):
            blocks[r][0].append(k >> 1); blocks[r][1].append(k & 1)
    return blocks
