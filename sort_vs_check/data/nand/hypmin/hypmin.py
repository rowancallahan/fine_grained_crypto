"""SAT search: NSL families over x,y_1..y_n (w=1 bit-j column), minimise drop
= M(S) - M(S|x:=0) under hypothesis sets built from sorter semantics.
usage: python3 hypmin.py n Kmax timeout  (prints table)"""
import sys, itertools, threading
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def thr(n, r):  # T_r over (x,y1..yn): at least r ones; point p: bit0 = x, bit t = y_t
    return [1 if bin(p).count('1') >= r else 0 for p in range(1 << (n + 1))]

def atoms(n):
    P = 1 << (n + 1)
    A = {'0': [0]*P, '1': [1]*P, 'x': [p & 1 for p in range(P)]}
    for t in range(1, n+1): A['y%d' % t] = [(p >> t) & 1 for p in range(P)]
    return A

def build(n, K, D, req, extra=None, witness=True, negx=False, prune=True, sub='zero', fan=False):
    """req: list of target tables that must be members. extra: 'fres' = some member f with
    f|rho = AND(y) (residual min).  D: drop <= D."""
    P = 1 << (n + 1); pool = IDPool(); cl = []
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
    if negx:
        ids = []
        for i in range(K):
            e = pool.id(('nx', i)); ids.append(e)
            for p in range(P): cl.append([-e, -f(i, p) if A['x'][p] else f(i, p)])
        cl.append(ids)
    # mo <= x with witness
    if witness:
        mo = [pool.id(('mo', i)) for i in range(K)]; cl.append(mo)
        for i in range(K):
            for p in range(P):
                if p & 1 == 0: cl.append([-mo[i], -f(i, p)])
        ws = []
        for p in range(P):
            if p & 1 == 0: continue
            for i in range(K):
                w = pool.id(('w', p, i)); ws.append(w)
                for m in range(K): cl.append([-w, -f(m, p)] if False else [-w, -mo[m], -f(m, p)])
                cl.append([-w, f(i, p), f(i, p ^ 1)]); cl.append([-w, -f(i, p), -f(i, p ^ 1)])
        cl.append(ws)
    if prune:   # WLOG: every member is used by a later gate, or required / mo / witness (removing an unused one never raises drop)
        for i in range(K):
            row = []
            for k in range(i+1, K):
                c = len([1 for _ in atoms(n)]) + i
                row += [pool.id(('s', 'a', k, c)), pool.id(('s', 'b', k, c))]
            for ti in range(len(req)): row.append(pool.id(('req', ti, i)))
            if witness:
                row.append(pool.id(('mo', i))); row.append(pool.id(('wi', i)))
            if extra == 'fres': row.append(pool.id(('fres', i)))
            cl.append(row)
        if witness:
            for p in range(P):
                for i in range(K):
                    if p & 1: cl.append([-pool.id(('w', p, i)), pool.id(('wi', i))])
    # restriction x:=0: points p even. r_i(p) = f(i,p)
    bit = lambda p, t: (p >> t) & 1
    if sub == 'zero': ev = [p for p in range(P) if bit(p,0) == 0]
    elif sub == 'x=y1': ev = [p for p in range(P) if bit(p,0) == bit(p,1)]
    elif sub == 'x=~y1': ev = [p for p in range(P) if bit(p,0) != bit(p,1)]
    elif sub == 'pair':   # x <- y2, y1 <- ~y2 (Stockmeyer pair substitution)
        ev = [p for p in range(P) if bit(p,0) == bit(p,2) and bit(p,1) != bit(p,2)]
    RA = {a: [A[a][p] for p in ev] for a in names}
    RA['0'] = [0]*len(ev); RA['1'] = [1]*len(ev)
    if sub == 'zero': RA['x'] = [0]*len(ev)
    if sub == 'pair':
        del RA['y1']       # y1 image is ~y2, not an atom of the residual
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
    if fan:   # every input atom has >=2 non-inverter readers NAND(a,h), h != a
        for a in names:
            if a in ('0','1'): continue
            rds = []
            for i in range(K):
                ca = names.index(a)
                rd = pool.id(('rd', i, a)); rds.append(rd)
                cl.append([-rd, pool.id(('s','a',i,ca)), pool.id(('s','b',i,ca))])
                cl.append([-rd, -pool.id(('s','a',i,ca)), -pool.id(('s','b',i,ca))])
            if K < 2: cl.append([])
            else: cl += CardEnc.atleast(lits=rds, bound=2, vpool=pool, encoding=EncType.seqcounter).clauses
    # drop <= D  <=>  #first >= K-D
    need = K - D
    if need > K: cl.append([])
    elif need > 0:
        enc = CardEnc.atleast(lits=first, bound=need, vpool=pool, encoding=EncType.seqcounter)
        cl += enc.clauses
    return cl, pool, f

def solve(n, K, D, req, extra=None, tmo=100, **kw):  # kw: witness,negx,prune,sub,fan
    cl, pool, f = build(n, K, D, req, extra, **kw)
    if [] in cl: return 'UNSAT', None
    s = Glucose4(bootstrap_with=cl)
    t = threading.Timer(tmo, lambda: s.interrupt()); t.start()
    r = s.solve_limited(expect_interrupt=True); t.cancel()
    if r is None: s.delete(); return 'TIMEOUT', None
    if not r: s.delete(); return 'UNSAT', None
    m = set(l for l in s.get_model() if l > 0); P = 1 << (n+1)
    tabs = [[1 if f(i, p) in m else 0 for p in range(P)] for i in range(K)]
    s.delete(); return 'SAT', tabs

def drop_of(n, tabs, sub='zero'):
    P = 1 << (n+1); A = atoms(n)
    bit = lambda p, t: (p >> t) & 1
    ev = {'zero': lambda p: bit(p,0) == 0, 'x=y1': lambda p: bit(p,0) == bit(p,1), 'x=~y1': lambda p: bit(p,0) != bit(p,1),
          'pair': lambda p: bit(p,0) == bit(p,2) and bit(p,1) != bit(p,2)}[sub]
    ev = [p for p in range(P) if ev(p)]
    at = {tuple(A[a][p] for p in ev) for a in A if a != 'x' and not (sub == 'pair' and a == 'y1')} | {tuple([0]*len(ev)), tuple([1]*len(ev))}
    if sub != 'zero' and sub != 'pair': at |= {tuple(A['x'][p] for p in ev)}
    img = {tuple(t[p] for p in ev) for t in tabs} - at
    return len(tabs) - len(img)
