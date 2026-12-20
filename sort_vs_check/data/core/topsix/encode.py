"""Encoding library for the adversarial SAT / LNS (see adv_sat.py)."""
import sys, itertools, json, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ev import *
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
ST = [(0,0,0,1),(0,1,1,1),(0,0,1,0),(0,1,0,0),(0,1,1,0)]
def build(m, r, K, kmode='both', symm=True, used=True):
    nin = 2*m; R = 1 << nin
    P = IDPool(); cl = []
    def v(*a): return P.id(a)
    rows = list(range(1, R))
    def inbit(i, t): return (t >> i) & 1
    # sorter targets per row
    tg = sorter_out_tables(m)
    tgt = [[(tg[p] >> t) & 1 for t in range(R)] for p in range(2*m)]
    G = list(range(nin, nin+r))
    def val(g, t):
        """literal or python bool for wire g at row t"""
        if g < nin: return bool(inbit(g, t))
        if t == 0: return False
        return v('val', g, t)
    for g in G:
        for k in ('s1', 's2'):
            cands = list(range(g))
            cl.append([v(k, g, j) for j in cands])
            for a, b in itertools.combinations(cands, 2): cl.append([-v(k, g, a), -v(k, g, b)])
        # first index < second index
        for j in range(g):
            for k2 in range(0, j+1): cl.append([-v('s1', g, j), -v('s2', g, k2)])
        ops = [v('op', g, o) for o in range(5)]
        cl.append(ops)
        for a, b in itertools.combinations(ops, 2): cl.append([-a, -b])
        for t in rows:
            u, w, x = v('u', g, t), v('w', g, t), v('val', g, t)
            for key, aux in (('s1', u), ('s2', w)):
                for j in range(g):
                    s = v(key, g, j); b = val(j, t)
                    if isinstance(b, bool): cl.append([-s, aux if b else -aux])
                    else: cl += [[-s, -aux, b], [-s, aux, -b]]
            o = ops
            # AND
            cl += [[-o[0], -x, u], [-o[0], -x, w], [-o[0], x, -u, -w]]
            # OR
            cl += [[-o[1], x, -u], [-o[1], x, -w], [-o[1], -x, u, w]]
            # u & ~w
            cl += [[-o[2], -x, u], [-o[2], -x, -w], [-o[2], x, -u, w]]
            # ~u & w
            cl += [[-o[3], -x, -u], [-o[3], -x, w], [-o[3], x, u, -w]]
            # XOR
            cl += [[-o[4], -x, u, w], [-o[4], -x, -u, -w], [-o[4], x, -u, w], [-o[4], x, u, -w]]
    # outputs
    for p in range(2*m):
        cl.append([v('o', p, g) for g in G])
        for a, b in itertools.combinations(G, 2): cl.append([-v('o', p, a), -v('o', p, b)])
        for g in G:
            for t in rows: cl.append([-v('o', p, g), val(g, t) if tgt[p][t] else -val(g, t)])
    # every gate used
    for g in (G if used else []):
        cl.append([v(k, h, g) for h in G if h > g for k in ('s1', 's2')] + [v('o', p, g) for p in range(2*m)])
    # symmetry: adjacent independent gates sorted by second-input index
    if symm:
        for g in G[:-1]:
            h = g + 1
            for k in range(h):
                for k2 in range(0, k):
                    cl.append([-v('s2', g, k) if k < g else 0, -v('s2', h, k2), v('s1', h, g), v('s2', h, g)] if False else
                              [x for x in ([-v('s2', g, k)] if k < g else []) + [-v('s2', h, k2), v('s1', h, g), v('s2', h, g)]])
    # kill constraint
    def alive_block(c):
        nonlocal cl
        D = [t for t in range(R) if inbit(0, t) == c and inbit(m, t) == c]
        free = [i for i in range(nin) if i not in (0, m)]
        al = {g: v('alive', c, g) for g in G}
        def lit(g, t): return val(g, t)
        for g in G:
            a = al[g]
            ones = []; zeros = []; okc1 = okc0 = True
            for t in D:
                L = lit(g, t)
                if isinstance(L, bool):
                    if L: okc1 = False  # a row with value 1 exists
                    else: okc0 = False
                else: ones.append(L); zeros.append(-L)
            # nonconstant: some row 1 and some row 0
            if okc1: cl.append([-a] + ones)
            if okc0: cl.append([-a] + zeros)
            for i in free:
                diff = []; agree = []; dtrue = atrue = False
                for t in D:
                    L = lit(g, t); b = bool(inbit(i, t))
                    if isinstance(L, bool):
                        if L != b: dtrue = True
                        else: atrue = True
                    else:
                        diff.append(-L if b else L); agree.append(L if b else -L)
                if not dtrue: cl.append([-a] + diff)
                if not atrue: cl.append([-a] + agree)
            for h in G:
                if h <= g: continue
                dl = []; el = []
                for t in D:
                    A, B = lit(g, t), lit(h, t)
                    d, e = v('d', c, g, h, t), v('e', c, g, h, t)
                    if isinstance(A, bool) and isinstance(B, bool):
                        cl.append([-d] if A == B else [-e])
                    elif isinstance(A, bool) or isinstance(B, bool):
                        cst, X = (A, B) if isinstance(A, bool) else (B, A)
                        cl += [[-d, -X if cst else X], [-e, X if cst else -X]]
                    else:
                        cl += [[-d, A, B], [-d, -A, -B], [-e, A, -B], [-e, -A, B]]
                    dl.append(d); el.append(e)
                cl.append([-a, -al[h]] + dl); cl.append([-a, -al[h]] + el)
        enc = CardEnc.atleast(lits=[al[g] for g in G], bound=r-K, vpool=P, encoding=EncType.seqcounter)
        cl.extend(enc.clauses)
    if kmode == 'both':
        alive_block(0); alive_block(1)
    elif kmode in ('0', '1'): alive_block(int(kmode))

    return cl, P, G, v, nin

def decode(model, G, v):
    mod = set(l for l in model if l > 0); gates = []
    for g in G:
        j = [x for x in range(g) if v('s1', g, x) in mod][0]; k = [x for x in range(g) if v('s2', g, x) in mod][0]
        o = [x for x in range(5) if v('op', g, x) in mod][0]
        gates.append((j, k, ST[o]))
    return gates
