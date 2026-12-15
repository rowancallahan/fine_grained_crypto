#!/usr/bin/env python3
"""Pair-comparison coverage of B2 sorter circuits.
Circuit format: data/machine/circ.py (wires 0..N-1 inputs, input bit p = position i*w+j, j=0 MSB;
gate = [a,b,tt], tt[2*va+vb]).  Truth tables are Python ints (bit x = value on input x)."""
import sys, os, itertools, json
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', 'experiments'))

def keyvals(x, n, w):
    return [sum(((x >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]

def wire_tts(circ, n, w):
    N = n*w; R = 1 << N; M = (1 << R) - 1
    inp = [sum(((x >> p) & 1) << x for x in range(R)) for p in range(N)]
    W = list(inp)
    for a, b, tt in circ['gates']:
        x, y = W[a], W[b]; r = 0
        if tt[0]: r |= ~x & ~y
        if tt[1]: r |= ~x & y
        if tt[2]: r |= x & ~y
        if tt[3]: r |= x & y
        W.append(r & M)
    return W, M

def cmp_classes(n, w):
    """{(i,j,t,kind): tt} for i<j, prefix length t (1..w), kind LE or LT, of the top t bits; class up to complement."""
    R = 1 << (n*w); M = (1 << R) - 1; out = {}
    for i, j in itertools.combinations(range(n), 2):
        for t in range(1, w+1):
            for kind in ('LE', 'LT'):
                v = 0
                for x in range(R):
                    ks = [k >> (w-t) for k in keyvals(x, n, w)]
                    if (ks[i] <= ks[j] if kind == 'LE' else ks[i] < ks[j]): v |= 1 << x
                out[(i, j, t, kind)] = min(v, M ^ v)
    return out

def check_sorts(circ, n, w):
    W, M = wire_tts(circ, n, w); R = 1 << (n*w)
    for h, o in enumerate(circ['outputs']):
        i, j = divmod(h, w)
        v = 0
        for x in range(R):
            if (sorted(keyvals(x, n, w))[i] >> (w-1-j)) & 1: v |= 1 << x
        if W[o] != v: return False
    return True

def coverage(circ, n, w, cls=None):
    """returns dict pair -> {'full': [(kind,wire)], 'prefix': [(t,kind,wire)]}"""
    cls = cls or cmp_classes(n, w)
    W, M = wire_tts(circ, n, w)
    norm = {}
    for idx, v in enumerate(W):
        if idx >= n*w: norm.setdefault(min(v, M ^ v), []).append(idx)
    res = {}
    for i, j in itertools.combinations(range(n), 2):
        d = {'full': [], 'prefix': []}
        for t in range(1, w+1):
            for kind in ('LE', 'LT'):
                tt = cls[(i, j, t, kind)]
                if tt in norm:
                    (d['full'] if t == w else d['prefix']).append((t, kind, norm[tt][0]))
        res[(i, j)] = d
    return res

def summarize(cov):
    full = sum(1 for d in cov.values() if d['full']); pre = sum(1 for d in cov.values() if d['prefix'])
    return full, pre
