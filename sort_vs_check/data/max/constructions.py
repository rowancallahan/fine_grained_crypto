#!/usr/bin/env python3
"""Explicit MAX(n,w) constructions in B2 and NAND, built gate by gate and verified by simulation against the spec.
Signals are (wire, neg): neg=True means the wire carries the complement.  B2: any 2-input op is one gate (negation free).
NAND: AND/OR are realised with polarity tracking (a NOT = NAND(x,x) is created lazily and cached).
Constructions:
  elim   : bit-serial MSB-first elimination with dead flags d_i (d_i' = d_i | (m & ~k_i), m_j = OR_i (k_ij & ~d_i)).
  tourn  : balanced tournament of n-1 max-of-two cells (cell = ripple compare + mux; see max2 below).
usage: constructions.py  -> prints table of gate counts and writes constructions.json."""
import json, random, itertools, sys

class B2:
    def __init__(s, N): s.N = N; s.g = []          # gate = (a,b,op4) op index 2*va+vb over raw wires
    basis = 'b2'
    def inp(s, p): return (p, False)
    def gate(s, A, B, f):
        """f(x,y) boolean fn on the *signal values*; returns signal.  One gate."""
        (a, na), (b, nb) = A, B
        op = [int(f(va ^ na, vb ^ nb)) for va in (0, 1) for vb in (0, 1)]   # table over raw wire values
        # table over raw values: raw va -> signal va^na
        s.g.append([a, b, op]); return (s.N + len(s.g) - 1, False)
    def AND(s, A, B): return s.gate(A, B, lambda x, y: x & y)
    def OR(s, A, B): return s.gate(A, B, lambda x, y: x | y)
    def XOR(s, A, B): return s.gate(A, B, lambda x, y: x ^ y)
    def fin(s, sig):
        w, n = sig
        assert not n, "output polarity"   # B2 builder keeps outputs positive (gate absorbs it)
        return w

class NAND:
    basis = 'nand'
    def __init__(s, N): s.N = N; s.g = []; s.cache = {}
    def inp(s, p): return (p, False)
    def _nand(s, a, b):
        key = (min(a, b), max(a, b))
        if key in s.cache: return s.cache[key]
        s.g.append([key[0], key[1]]); w = s.N + len(s.g) - 1; s.cache[key] = w; return w
    def wire(s, sig, pol):
        """wire carrying signal value xor pol-flag: pol=False -> carries sig, True -> carries ~sig"""
        w, neg = sig
        if neg == pol: return w
        return s._nand(w, w)
    def AND(s, A, B):  # returns signal A&B
        return (s._nand(s.wire(A, False), s.wire(B, False)), True)
    def OR(s, A, B):
        return (s._nand(s.wire(A, True), s.wire(B, True)), False)
    def XOR(s, A, B):
        a, b = s.wire(A, False), s.wire(B, False); t = s._nand(a, b)
        return (s._nand(s._nand(a, t), s._nand(b, t)), False)
    def fin(s, sig): return s.wire(sig, False)

def neg(S): return (S[0], not S[1])

def elim(C, n, w):
    """C builder. returns outputs wires."""
    key = lambda i, j: C.inp(i*w + j)
    dead = [None]*n; outs = []
    for j in range(w):
        t = []
        for i in range(n):
            k = key(i, j); t.append(k if dead[i] is None else C.AND(k, neg(dead[i])))
        m = t[0]
        for x in t[1:]: m = C.OR(m, x)
        outs.append(C.fin(m))
        if j < w-1:
            for i in range(n):
                nd = C.AND(m, neg(key(i, j)))
                dead[i] = nd if dead[i] is None else C.OR(dead[i], nd)
    return outs

def max2(C, A, B):
    """A,B lists of signals (MSB first); LSB-first ripple z=[a>=b] (z'=x?a:z, x=a^b), then out_j = z ? a_j : b_j = b_j ^ (z & x_j)."""
    w = len(A)
    if w == 1: return [C.OR(A[0], B[0])]
    xs = [C.XOR(A[j], B[j]) for j in range(w)]; z = None
    for j in range(w-1, -1, -1):
        a, b = A[j], B[j]
        if z is None: z = C.OR(a, neg(b))
        else: z = C.XOR(z, C.AND(xs[j], C.XOR(a, z)))
    return [C.OR(A[0], B[0])] + [C.XOR(B[j], C.AND(z, xs[j])) for j in range(1, w)]

def tourn(C, n, w):
    cur = [[C.inp(i*w + j) for j in range(w)] for i in range(n)]
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur) - 1, 2): nxt.append(max2(C, cur[i], cur[i+1]))
        if len(cur) % 2: nxt.append(cur[-1])
        cur = nxt
    return [C.fin(s) for s in cur[0]]

def spec(x, n, w):
    ks = [sum(((x >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]
    m = max(ks); return [(m >> (w-1-j)) & 1 for j in range(w)]

def verify(basis, N, g, outs, n, w, samples=20000):
    rows = range(1 << N) if N <= 14 else (random.getrandbits(N) for _ in range(samples))
    for x in rows:
        v = [(x >> p) & 1 for p in range(N)]
        for gate in g:
            if basis == 'nand': v.append(1 - (v[gate[0]] & v[gate[1]]))
            else: v.append(gate[2][2*v[gate[0]] + v[gate[1]]])
        if [v[o] for o in outs] != spec(x, n, w): return False
    return True

def build(kind, basis, n, w):
    C = (B2 if basis == 'b2' else NAND)(n*w)
    outs = elim(C, n, w) if kind == 'elim' else tourn(C, n, w)
    ok = verify(basis, n*w, C.g, outs, n, w)
    return {'kind': kind, 'basis': basis, 'n': n, 'w': w, 'size': len(C.g), 'verified': ok, 'gates': C.g, 'outputs': outs}

if __name__ == '__main__':
    res = []
    for basis in ('b2', 'nand'):
        for kind in ('elim', 'tourn'):
            for n in range(2, 7):
                for w in range(1, 7):
                    r = build(kind, basis, n, w); res.append(r)
                    assert r['verified'], (kind, basis, n, w)
    json.dump(res, open('constructions.json', 'w'))
    for basis in ('b2', 'nand'):
        for kind in ('elim', 'tourn'):
            print(basis, kind)
            for n in range(2, 7): print('  n=%d:' % n, [r['size'] for r in res if r['basis']==basis and r['kind']==kind and r['n']==n])
