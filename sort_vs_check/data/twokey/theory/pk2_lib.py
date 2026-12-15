"""pk2_lib: rlSide computation (exact, as Lean rlNo/rlSide) for circuits over (n keys, w bits).
Conventions as keyfix/phi.py: assignment index a, variable v = bit v of a; key i bit j (j=0 MSB) = var i*w+j.
Gate = (op4, a, b); op4=(f00,f01,f10,f11) indexed by (A,B).  Wire tables = python ints over 2^V bits.
rl(k,val) = rank(U) - rank(U|M) - w, U = span(1, inputs, non-output nontrivial classes of the wire set).
rlSide c=false -> val=0, c=true -> val=1 (dual symmetric; verified in keyfix PHIK_ZERO)."""
import random
def var_tables(V):
    S = 1 << V; vt = []
    for v in range(V):
        blk = ((1 << (1 << v)) - 1) << (1 << v); t = 0; per = 1 << (v + 1)
        for s in range(0, S, per): t |= blk << s
        vt.append(t)
    return vt
def rank(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1; p = piv.get(h)
            if p is None: piv[h] = v; break
            v ^= p
    return len(piv)
class Ctx:
    def __init__(s, n, w):
        s.n, s.w, s.V = n, w, n * w; V = s.V; s.S = 1 << V; s.FULL = (1 << s.S) - 1
        s.vt = var_tables(V)
        F = [0] * (n * w)
        for a in range(s.S):
            keys = sorted(sum(((a >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n))
            for i, k in enumerate(keys):
                for j in range(w):
                    if (k >> (w - 1 - j)) & 1: F[i * w + j] |= 1 << a
        s.F = F; s.Fc = {min(f, s.FULL ^ f) for f in F}
        s.triv = {0} | {min(t, s.FULL ^ t) for t in s.vt}
        s.masks = []
        for k in range(n):
            for val in (0, (1 << w) - 1):
                M = s.FULL
                for j in range(w):
                    v = k * w + j; b = (val >> (w - 1 - j)) & 1
                    M &= s.vt[v] if b else (s.vt[v] ^ s.FULL)
                s.masks.append(M)
    def gate(s, op, A, B):
        FULL = s.FULL; r = 0
        if op[0]: r |= (A ^ FULL) & (B ^ FULL)
        if op[1]: r |= (A ^ FULL) & B
        if op[2]: r |= A & (B ^ FULL)
        if op[3]: r |= A & B
        return r
    def tables(s, gates):
        T = list(s.vt)
        for op, a, b in gates:
            A = 0 if a < 0 else T[a]; B = 0 if b < 0 else T[b]
            T.append(s.gate(op, A, B))
        return T
    def canon(s, t): return min(t, s.FULL ^ t)
    def match(s, T):
        """for each output target pick the lowest wire index whose class matches; None if missing"""
        pos = {}
        for i, t in enumerate(T):
            pos.setdefault(s.canon(t), i)
        return [pos.get(s.canon(f)) for f in s.F]
    def cone(s, gates, outs):
        V = s.V; need = set(o for o in outs if o >= V); stack = list(need)
        while stack:
            g = stack.pop(); op, a, b = gates[g - V]
            for x in (a, b):
                if x >= V and x not in need: need.add(x); stack.append(x)
        return need
    def nonout_tables(s, T, need):
        seen = {}
        for g in need:
            c = s.canon(T[g])
            if c in s.triv or c in s.Fc: continue
            seen.setdefault(c, T[g])
        return list(seen.values())
    def rls(s, T, need):
        U = [s.FULL] + s.vt + s.nonout_tables(T, need)
        d0 = rank(U)
        return [d0 - rank([u & M for u in U]) - s.w for M in s.masks]
    def eval(s, gates, outs=None):
        T = s.tables(gates); m = s.match(T) if outs is None else outs
        if any(x is None for x in m): return None
        need = s.cone(gates, m)
        r = s.rls(T, need)
        return r, len(need)
def load(fn):
    import json
    c = json.load(open(fn)); g = c['gates']
    if g and isinstance(g[0][0], int): g = [[op, a, b] for a, b, op in g]
    return c['n'], c['w'], [(tuple(op), a, b) for op, a, b in g], c.get('outputs')
