"""Phi measure library (exact GF(2) rank over truth tables, python ints).
Convention: assignment index a in [0,2^V); variable v = bit v of a; key i bit j (j=0 MSB) = variable i*w+j.
Restriction to a subcube is represented WITHOUT compression: a function f restricted to cube M is f & M (M = indicator
bit-vector of the cube), complement inside the cube is f ^ M.  Rank/classes are unchanged by this representation.

Phi(S; Out) = |Out classes| + dim span(1, inputs, NON-output classes) - 1 - (#free inputs)
   Out = classes (up to complement) of the designated sorter outputs F (nw of them for n>=2)
   NON-output classes = all nontrivial classes of S that are not in Out.
Residual S|rho (key k := c^w): wires restricted, Out' = classes of the residual (n-1)-key sorter F' computed directly from W.
"""
import json, sys, itertools, os, glob

def load(fn):
    c = json.load(open(fn))
    if 'n' not in c or 'gates' not in c or 'outputs' not in c: return None
    if c.get('kind') == 'check': return None
    g = c['gates']
    if g and isinstance(g[0][0], int):          # machine format [a,b,op4]
        g = [[op, a, b] for a, b, op in g]
    return dict(n=c['n'], w=c['w'], gates=[(tuple(op), a, b) for op, a, b in g], outputs=list(c['outputs']))

def var_tables(V):
    S = 1 << V; vt = []
    for v in range(V):
        # bit pattern: blocks of 2^v zeros then ones
        blk = ((1 << (1 << v)) - 1) << (1 << v)          # ones in upper half of a 2^(v+1) block
        t = 0; per = 1 << (v + 1)
        for s in range(0, S, per): t |= blk << s
        vt.append(t)
    return vt

def wire_tables(c):
    n, w = c['n'], c['w']; V = n * w; S = 1 << V; FULL = (1 << S) - 1
    wires = var_tables(V)
    for op, a, b in c['gates']:
        A = 0 if a == -1 else wires[a]; B = 0 if b == -1 else wires[b]
        r = 0
        if op[0]: r |= (A ^ FULL) & (B ^ FULL)
        if op[1]: r |= (A ^ FULL) & B
        if op[2]: r |= A & (B ^ FULL)
        if op[3]: r |= A & B
        wires.append(r)
    return V, FULL, wires

def sorter_tables(n, w, free=None, M=None):
    """F[p], p=i*w+j: true sorter output tables (full cube)."""
    V = n * w; S = 1 << V
    F = [0] * (n * w)
    for a in range(S):
        keys = sorted(sum(((a >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n))
        for i, k in enumerate(keys):
            for j in range(w):
                if (k >> (w - 1 - j)) & 1: F[i * w + j] |= 1 << a
    return F

def cube_mask(V, fixed):
    """indicator of subcube with variables fixed {v: bit}"""
    vt = var_tables(V); FULL = (1 << (1 << V)) - 1; M = FULL
    for v, b in fixed.items(): M &= vt[v] if b else (vt[v] ^ FULL)
    return M

def residual_sorter(n, w, k, val, V):
    """residual (n-1)-key sorter outputs as truth tables over the full V-cube (valid on subcube key k := val)."""
    S = 1 << V; F = [0] * ((n - 1) * w)
    for a in range(S):
        keys = [sum(((a >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n) if i != k]
        keys.sort()
        for i, kk in enumerate(keys):
            for j in range(w):
                if (kk >> (w - 1 - j)) & 1: F[i * w + j] |= 1 << a
    return F

def rank(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            p = piv.get(h)
            if p is None: piv[h] = v; break
            v ^= p
    return len(piv)

class Inst:
    """a (restricted) instance: wires (all, incl. inputs), cube mask M, free variable tables, designated output tables"""
    def __init__(s, wires, M, freevars, outs, nfree_keys_bits=None):
        s.M = M; s.free = [v & M for v in freevars]; s.nfree = len(freevars)
        s.canon = lambda t: min(t & M, (t & M) ^ M)
        s.triv = {0} | {s.canon(v) for v in freevars}
        s.cls = {}                       # class -> representative (restricted table)
        for t in wires:
            cc = s.canon(t)
            if cc not in s.triv and cc not in s.cls: s.cls[cc] = t & M
        s.outcls = {s.canon(o) for o in outs}
        s.out_ok = all(oc in s.cls or oc in s.triv for oc in s.outcls)   # outputs present as wires (class)
        s.out_triv = [oc for oc in s.outcls if oc in s.triv]
        s.N = len(s.cls)
        s.nonout = [r for cc, r in s.cls.items() if cc not in s.outcls]
        s.nout = len([1 for oc in s.outcls if oc not in s.triv])
        s.rank_all = rank([M] + s.free + s.nonout)
        s.Rno = s.rank_all - 1 - s.nfree
        s.Phi = s.nout + s.Rno

def build(c):
    n, w = c['n'], c['w']; V, FULL, wires = wire_tables(c)
    F = sorter_tables(n, w)
    vt = wires[:V]
    return dict(c=c, n=n, w=w, V=V, FULL=FULL, wires=wires, F=F, vt=vt)

def exact_sorter(B):
    """all sorter outputs are wires up to complement (class level; Lean IsWire is exact membership, a stronger
    hypothesis, but Phi only sees classes)"""
    W = set(B['wires']) | {B['FULL'] ^ x for x in B['wires']}; return all(f in W for f in B['F'])

def base(B):
    return Inst(B['wires'], B['FULL'], B['vt'], B['F'])

def restrict(B, k, val):
    n, w, V = B['n'], B['w'], B['V']
    fixed = {k * w + j: (val >> (w - 1 - j)) & 1 for j in range(w)}
    M = cube_mask(V, fixed)
    free = [B['vt'][v] for v in range(V) if v not in fixed]
    Fp = residual_sorter(n, w, k, val, V)
    I = Inst(B['wires'], M, free, Fp)
    return I, M, fixed

def rl_noout(B, I0, M, fixed):
    """dim U_no - dim (U_no restricted) - w, U_no = span(1, inputs, non-output classes of S)"""
    U = [B['FULL']] + B['vt'] + I0.nonout
    d0 = rank(U); d1 = rank([u & M for u in U])
    return d0 - d1 - B['w'], d0, d1

def analyse(B, extreme_only=True):
    n, w = B['n'], B['w']
    I0 = base(B); rows = []
    for k in range(n):
        for val in (0, (1 << w) - 1):
            I1, M, fixed = restrict(B, k, val)
            rl, d0, d1 = rl_noout(B, I0, M, fixed)
            rows.append(dict(k=k, val=val, Phi1=I1.Phi, drop=I0.Phi - I1.Phi, rl=rl, N1=I1.N, out_ok=I1.out_ok,
                             nout1=I1.nout, Rno1=I1.Rno, bound=w + rl, hold_c=(I0.Phi - I1.Phi >= w + rl),
                             nonout_sub=None))
    return I0, rows

def files():
    root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
    out = []
    for fn in sorted(glob.glob(root + '/**/*.json', recursive=True)):
        out.append(fn)
    return out
