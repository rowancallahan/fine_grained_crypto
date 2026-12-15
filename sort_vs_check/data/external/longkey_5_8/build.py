#!/usr/bin/env python3
"""Explicit constructions (upper bounds on NF, N metric: nontrivial classes up to complement, hash-consed so duplicate
functions are free, constants/literals/negations free).  Gate-level builder over m variables with bigint truth tables.
 clamp1(a,n,w): one free key.   clamp2(a,n,w): two free keys (x,y) merged against n-2 constants."""
import sys, random
sys.path.insert(0, '.')
from lk import *

class B:
    def __init__(s, m):
        s.m = m; s.R = 1 << m; s.full = (1 << s.R) - 1
        s.lits = [tt_of(lambda r, v=v: (r >> v) & 1, m) if m <= 10 else s._lit(v) for v in range(m)]
        s.triv = {0, s.full}
        for t in s.lits: s.triv |= {t, s.full ^ t}
        s.fam = set()
    def _lit(s, v):  # fast literal tt for big m
        blk = (1 << (1 << v)) - 1          # 2^v ones
        pat = ((1 << (1 << v)) - 1) << (1 << v)   # zeros then ones in a 2^(v+1) period
        t = 0; per = 1 << (v + 1)
        unit = pat
        # replicate
        t = unit; width = per
        while width < s.R:
            t |= t << width; width *= 2
        return t
    def reg(s, t):
        if t not in s.triv: s.fam.add(min(t, s.full ^ t))
        return t
    def AND(s, u, v): return s.reg(u & v)
    def OR(s, u, v): return s.reg(u | v)
    def XOR(s, u, v): return s.reg(u ^ v)
    def NOT(s, u): return s.full ^ u
    def MAJ(s, a, b, c): return s.OR(s.AND(a, b), s.AND(c, s.OR(a, b)))
    @property
    def nf(s): return len(s.fam)

def const_bit(c, B_): return B_.full if c else 0

def thr_suffix(b, xbits, a, w):
    """[x >= a] for x with bits xbits[0..w-1] (0 = MSB), LSB-first suffix chain; hash-consing shares equal suffix functions"""
    t = b.full  # empty suffix: x>=a true
    for i in range(w - 1, -1, -1):
        ab = (a >> (w - 1 - i)) & 1
        t = b.AND(xbits[i], t) if ab else b.OR(xbits[i], t)
    return t

def clamp1(a, n, w, ret_outs=False):
    b = B(w)
    xb = [b.lits[w - 1 - i] for i in range(w)]  # bit i (0=MSB) is variable w-1-i (x integer LSB=var0)
    aa = [0] + list(a) + [(1 << w) - 1]
    t = [b.full] + [thr_suffix(b, xb, ai, w) for ai in a] + [0]     # t_j = [x>=a_j], j=0..n, t_0=1, t_n=0
    outs = []
    for j in range(n):
        e = b.AND(t[j], b.NOT(t[j + 1]))
        for bit in range(w):
            al = (aa[j] >> (w - 1 - bit)) & 1; be = (aa[j + 1] >> (w - 1 - bit)) & 1
            xbit = xb[bit]
            if al == 0 and be == 0: o = b.AND(e, xbit)
            elif al == 0 and be == 1: o = b.OR(t[j + 1], b.AND(t[j], xbit))
            elif al == 1 and be == 0: o = b.OR(b.NOT(t[j]), b.AND(xbit, b.NOT(t[j + 1])))
            else: o = b.OR(b.NOT(e), xbit)
            outs.append(o)
    # verify
    ref = clamp_tts(a, n, w)
    for o, r in zip(outs, ref): assert o == r
    return b.nf

def clamp2_tts(a, n, w):
    """outputs of n words sorted merge of x,y (vars: x bits = vars 0..w-1 as integer LSB=var0, y = vars w..2w-1) and constants a (n-2)"""
    m = 2 * w
    outs = [0] * (n * w)
    R = 1 << m
    # compute row-wise with python ints (65536 rows * n words)
    import itertools
    cols = [[0] * (n * w) for _ in range(1)]
    acc = [0] * (n * w)
    for r in range(R):
        x = r & ((1 << w) - 1); y = r >> w
        s = sorted(list(a) + [x, y])
        for j in range(n):
            v = s[j]
            for bit in range(w):
                if (v >> (w - 1 - bit)) & 1: acc[j * w + bit] |= 1 << r
    return acc

def clamp2(a, n, w):
    m = 2 * w
    b = B(m)
    xb = [b.lits[w - 1 - i] for i in range(w)]
    yb = [b.lits[2 * w - 1 - i] for i in range(w)]
    # s = [x <= y]: ripple LSB first  c = x_i<=y_i chain: c' = maj(~x_i, y_i, c)
    c = b.full
    for i in range(w - 1, -1, -1): c = b.MAJ(b.NOT(xb[i]), yb[i], c)
    # swap: lo = s?x:y, hi = s?y:x ; d = x^y ; sd = s&d ; lo = x ^ ... : if s lo=x else y : lo = y ^ (s & d)
    lo = []; hi = []
    for i in range(w):
        d = b.XOR(xb[i], yb[i]); sd = b.AND(c, d)
        lo.append(b.XOR(yb[i], sd)); hi.append(b.XOR(xb[i], sd))
    m_ = n - 2
    aa = [0] + list(a) + [(1 << w) - 1]
    TL = [None] + [thr_suffix(b, lo, ai, w) for ai in a]   # TL[i]=[L>=a_i], i=1..m_
    TH = [None] + [thr_suffix(b, hi, ai, w) for ai in a]
    one, zero = b.full, 0
    def T(arr, i):  # i in 1..m_ else boundaries: i<=0 ->1 ; i>m_ -> 0
        if i <= 0: return one
        if i > m_: return zero
        return arr[i]
    outs = []
    for j in range(n):
        # cases: j<p : a_{j+1}  [TL_{j+1}];  j==p : L [TL_j & ~TL_{j+1}];  p<j<=q : a_j [~TL_j & TH_j];
        #        j==q+1 : H [TH_{j-1} & ~TH_j];  j>=q+2 : a_{j-1} [~TH_{j-1}]
        c1 = T(TL, j + 1)
        c2 = b.AND(T(TL, j), b.NOT(T(TL, j + 1)))
        c3 = b.AND(b.NOT(T(TL, j)), T(TH, j))
        c4 = b.AND(T(TH, j - 1), b.NOT(T(TH, j)))
        c5 = b.NOT(T(TH, j - 1))
        # but conditions overlap-free? c1 (p>=j+1), c2 (p=j), c3 (p<j<=q), c4 (q=j-1), c5 (q<j-1): partition when p<=q
        for bit in range(w):
            terms = []
            if j + 1 <= m_ + 1 and ((aa[min(j + 1, m_ + 1)] >> (w - 1 - bit)) & 1) and j + 1 <= m_: terms.append(c1)
            terms.append(b.AND(c2, lo[bit]))
            if 1 <= j <= m_ and ((aa[j] >> (w - 1 - bit)) & 1): terms.append(c3)
            terms.append(b.AND(c4, hi[bit]))
            if 1 <= j - 1 <= m_ and ((aa[j - 1] >> (w - 1 - bit)) & 1): terms.append(c5)
            o = 0
            for t_ in terms: o = b.OR(o, t_) if o else t_
            outs.append(o)
    ref = clamp2_tts(a, n, w) if m <= 16 else None
    if ref is not None:
        for k, (o, r) in enumerate(zip(outs, ref)): assert o == r, (k, a)
    return b.nf

if __name__ == '__main__':
    random.seed(3)
    print("item1 construction NF_N (hash-consed), and distinct output classes (lower bound), adversarial spread from outcount")
    import outcount
    for n, w, a in [(3,3,(2,4)),(4,3,(1,3,5)),(5,3,(1,2,3,5)),(5,4,(1,3,6,10)),
                    (5,8,[73,101,154,199]),(5,8,[51,102,153,204]),
                    (8,8,[36,72,107,125,154,186,221]),(16,8,[18,39,54,63,75,92,109,126,145,158,175,188,206,219,239])]:
        print(n, w, a, "outputs", outcount.fastclasses(a, n, w), "construction", clamp1(a, n, w), flush=True)
