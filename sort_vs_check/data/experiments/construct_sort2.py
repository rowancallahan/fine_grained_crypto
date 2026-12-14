#!/usr/bin/env python3
"""Explicit constructions for sort(2,w); blocks found by exact SAT synthesis (synth.py); full circuits verified on all 4^w inputs.
Circuit = (nin, gates[(j,k,tt4)], outs). Wires 0..w-1 = a (MSB first), w..2w-1 = b. Outputs: min bits (MSB first) then max bits."""
import sys, json, itertools
from synth import synth

class C:
    def __init__(s, nin): s.nin=nin; s.g=[]
    def inst(s, blk, ins):
        gates, outs = blk
        m = {i: ins[i] for i in range(len(ins))}
        for t,(j,k,tt) in enumerate(gates):
            s.g.append((m[j], m[k], tt)); m[len(ins)+t] = s.nin+len(s.g)-1
        return [m[o] for o in outs]

def blk(nin, f, nout_rows, k0=1, tl=100, notdep=None):
    rows = [(x, f(*x)) for x in itertools.product((0,1), repeat=nin)]
    for k in range(k0, 20):
        r = synth(nin, rows, k, tlim=tl, notdep=notdep)
        if r == 'unk': raise Exception('timeout')
        if r: return r

def build_lsb(w):
    """LSB-first: c_j = [a-suffix > b-suffix]; s = c_top; per-bit block (c,a,b,s)->(c',min,max). cost 7w-3 (w>=2)."""
    if w == 1:
        B = blk(2, lambda a,b:(a&b,a|b), 2); c = C(2); mn,mx = c.inst(B,[0,1]); return c, [mn,mx]
    top = blk(3, lambda cc,a,b:(cc if a==b else int(a>b), a&b, a|b), 3)           # c,a,b -> s,min,max
    mid = blk(4, lambda cc,a,b,s:(cc if a==b else int(a>b), b if s else a, a if s else b), 3, notdep=(0,3))
    low = blk(3, lambda a,b,s:(int(a>b), b if s else a, a if s else b), 3, notdep=(0,2))
    c = C(2*w); mins=[None]*w; maxs=[None]*w
    # we need s before the low/mid blocks' outputs: build wires in two passes -> do it by constructing in order with s as forward ref.
    # Forward ref trick: compute chain of c' using the blocks, but s is only known at the end; gates reading s are instantiated with a placeholder and patched.
    PH = -1
    cp, mins[w-1], maxs[w-1] = c.inst(low, [w-1, 2*w-1, PH])
    for j in range(w-2, 0, -1):
        cp, mins[j], maxs[j] = c.inst(mid, [cp, j, w+j, PH])
    s, mins[0], maxs[0] = c.inst(top, [cp, 0, w])
    c.g = [(s if j==PH else j, s if k==PH else k, tt) for j,k,tt in c.g]
    return toposort(c, mins+maxs)

def toposort(c, outs):
    nin = c.nin; n = len(c.g); order = []; state = {}
    def visit(w):
        if w < nin or w in state: return
        state[w] = 1
        j,k,tt = c.g[w-nin]; visit(j); visit(k); order.append(w)
    for w in range(nin, nin+n): visit(w)
    new = {i:i for i in range(nin)}
    d = C(nin)
    for w in order:
        j,k,tt = c.g[w-nin]; d.g.append((new[j], new[k], tt)); new[w] = nin+len(d.g)-1
    return d, [new[o] for o in outs]

def build_msb(w):
    """MSB-first 2-bit state machine (eq/lt/gt), cost 4 + 8(w-2) + 5 = 8w-7 (w>=2)."""
    from step import rows_for
    codes = ((0,0),(0,1),(1,0))
    def get(kind):
        rows = rows_for(codes, first=kind=='first', last=kind=='last')
        nin = 2 if kind=='first' else 4
        rows = [((r[0][2:] if kind=='first' else r[0]), r[1]) for r in rows]
        for k in range(1,20):
            r = synth(nin, rows, k, tlim=100)
            if r: return r
    F, M, L = get('first'), get('mid'), get('last')
    c = C(2*w); mins=[None]*w; maxs=[None]*w
    o = c.inst(F, [0, w]); mins[0],maxs[0]=o[0],o[1]; st=o[2:]
    for j in range(1, w-1):
        o = c.inst(M, st+[j, w+j]); mins[j],maxs[j]=o[0],o[1]; st=o[2:]
    o = c.inst(L, st+[w-1, 2*w-1]); mins[w-1],maxs[w-1]=o[0],o[1]
    return c, mins+maxs

def verify(c, outs, w):
    nin = 2*w
    for x in range(1<<nin):
        a = [(x>>(w-1-j))&1 for j in range(w)]; b = [(x>>(2*w-1-j))&1 for j in range(w)]   # unused order; below uses inputs directly
        v = [(x>>i)&1 for i in range(nin)]
        for j,k,tt in c.g: v.append(tt[2*v[j]+v[k]])
        A = int(''.join(map(str,v[:w])),2); B = int(''.join(map(str,v[w:2*w])),2)
        got = [v[o] for o in outs]
        exp = list(map(int, format(min(A,B),'0%db'%w)+format(max(A,B),'0%db'%w)))
        assert got == exp, (w, x)
    return True

if __name__ == '__main__':
    which = sys.argv[1]; W = int(sys.argv[2])
    res = {}
    for w in range(2, W+1):
        c, outs = (build_lsb if which=='lsb' else build_msb)(w)
        verify(c, outs, w)
        print(which, w, len(c.g), 'verified', flush=True)
        res[w] = {'gates': c.g, 'outputs': outs, 'size': len(c.g)}
    json.dump(res, open('sort2_%s.json'%which,'w'))
