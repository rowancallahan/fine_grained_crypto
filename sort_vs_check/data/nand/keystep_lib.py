"""Library: per-key drop M(S)-M(S|rho) for NAND families (data only).
Circuit = (N, gates[[a,b],...] (wire numbering: inputs 0..N-1 first), outs).  Family S = functions of live gates."""
import numpy as np, itertools, random, sys, json

_cache = {}
def base(N):
    if N in _cache: return _cache[N]
    R = 1 << N; full = (1 << R) - 1
    ins = []
    for p in range(N):
        blk = ((1 << (1 << p)) - 1) << (1 << p)
        ins.append(full // ((1 << (1 << (p + 1))) - 1) * blk)
    _cache[N] = (full, ins); return _cache[N]

def targets(n, w):
    """sorter output truth tables as ints (key i bit j at pos i*w+j, bit0=MSB, ascending)."""
    N = n * w; R = 1 << N
    x = np.arange(R, dtype=np.int64)
    keys = np.zeros((n, R), dtype=np.int64)
    for i in range(n):
        v = np.zeros(R, dtype=np.int64)
        for j in range(w): v = 2 * v + ((x >> (i * w + j)) & 1)
        keys[i] = v
    ks = np.sort(keys, axis=0)
    out = []
    for i in range(n):
        for j in range(w):
            bits = ((ks[i] >> (w - 1 - j)) & 1).astype(np.uint8)
            out.append(int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little'))
    return out

def tts(N, gates):
    full, ins = base(N); v = list(ins)
    for a, b in gates: v.append(full ^ (v[a] & v[b]))
    return v

def live(N, gates, outs):
    L = set(); st = [o for o in outs if o >= N]
    while st:
        g = st.pop()
        if g in L: continue
        L.add(g)
        for u in gates[g - N]:
            if u >= N: st.append(u)
    return L

def masks(n, w):
    N = n * w; full, ins = base(N); res = {}
    for k in range(n):
        for c in (0, 1):
            m = full
            for j in range(w): m &= ins[k * w + j] if c else full ^ ins[k * w + j]
            res[k, c] = m
    return res

def Mcount(vals, N, mask, full):
    """distinct non-const non-projection restricted functions among vals (iterable of int tts)."""
    _, ins = base(N)
    atoms = {i & mask for i in ins} | {0, mask}
    return len({v & mask for v in vals} - atoms)

def drops(N, gates, outs, msk, val=None, LV=None):
    """returns (M0, {(k,c): drop})"""
    full, ins = base(N)
    if val is None: val = tts(N, gates)
    if LV is None: LV = live(N, gates, outs)
    fam = [val[g] for g in LV]
    M0 = Mcount(fam, N, full, full)
    return M0, {kc: M0 - Mcount(fam, N, m, full) for kc, m in msk.items()}

def sorts(val, outs, tg):
    return all(val[o] == t for o, t in zip(outs, tg))

# ---------- constructions -------------
class C:
    def __init__(s, N): s.N = N; s.g = []
    def nand(s, a, b): s.g.append([min(a, b), max(a, b)]); return s.N + len(s.g) - 1
    def inv(s, a): return s.nand(a, a)

def le_ripple(c, A, B):
    w = len(A); z = None
    for j in range(w - 1, -1, -1):
        a, b = A[j], B[j]
        if z is None:
            g = c.nand(a, b); z = c.nand(a, g)
        else:
            g = c.nand(b, z); h = c.nand(a, g); i = c.nand(b, h); jj = c.nand(z, h); z = c.nand(i, jj)
    return z

def swap_cell(c, s, a, b):
    g0 = c.nand(s, a); g1 = c.nand(s, b); g2 = c.nand(a, g0); g3 = c.nand(b, g1); g4 = c.nand(g1, g2)
    g5 = c.nand(g0, g3); return g5, g4

def sorter2(c, A, B, variant='swap'):
    w = len(A)
    if w == 1:
        g = c.nand(A[0], B[0]); mn = c.inv(g); mx = c.nand(c.inv(A[0]), c.inv(B[0])); return [mn], [mx]
    s = le_ripple(c, A, B); mn, mx = [], []
    for j in range(w):
        m, M = swap_cell(c, s, A[j], B[j]); mn.append(m); mx.append(M)
    return mn, mx

NETS = {
 4: {'opt1': [(0,1),(2,3),(0,2),(1,3),(1,2)], 'opt2': [(0,2),(1,3),(0,1),(2,3),(1,2)],
     'opt3': [(0,3),(1,2),(0,1),(2,3),(1,2)], 'bubble': [(0,1),(1,2),(2,3),(0,1),(1,2),(0,1)],
     'insert': [(0,1),(1,2),(0,1),(2,3),(1,2),(0,1)]},
 5: {'opt1': [(0,1),(3,4),(2,4),(2,3),(0,3),(0,2),(1,4),(1,3),(1,2)],
     'opt2': [(0,1),(2,3),(0,2),(1,3),(1,2),(3,4),(2,3),(1,2),(0,1)][:0] or [(0,3),(1,4),(0,2),(1,3),(0,1),(2,4),(1,2),(3,4),(2,3)],
     'insert': [(0,1),(1,2),(0,1),(2,3),(1,2),(0,1),(3,4),(2,3),(1,2),(0,1)]},
}
def sorter_net(n, w, net):
    c = C(n * w); keys = [[i * w + j for j in range(w)] for i in range(n)]
    for (i, j) in net: keys[i], keys[j] = sorter2(c, keys[i], keys[j])
    return c.g, [x for k in keys for x in k]

def b2_to_nand(d):
    N = d['n'] * d['w']; c = C(N); cache = {}
    def nand(a, b):
        k = (min(a, b), max(a, b))
        if k in cache: return cache[k]
        r = c.nand(a, b); cache[k] = r; return r
    sig = {i: {True: i} for i in range(N)}
    def get(w, pol):
        s = sig[w]
        if pol in s: return s[pol]
        o = s[not pol]; r = nand(o, o); s[pol] = r; return r
    for gi, (a, b, tt) in enumerate(d['gates']):
        w = N + gi; ones = [(i >> 1, i & 1) for i in range(4) if tt[i]]
        if len(ones) == 1:
            va, vb = ones[0]; sig[w] = {False: nand(get(a, bool(va)), get(b, bool(vb)))}
        elif len(ones) == 3:
            zs = [(i >> 1, i & 1) for i in range(4) if not tt[i]][0]
            sig[w] = {True: nand(get(a, bool(zs[0])), get(b, bool(zs[1])))}
        elif len(ones) == 2:
            if tt in ([0,1,1,0], [1,0,0,1]):
                A = get(a, True); B = get(b, True); t = nand(A, B); u = nand(A, t); v = nand(B, t); x = nand(u, v)
                sig[w] = {True: x} if tt == [0,1,1,0] else {False: x}
            elif tt == [0,0,1,1]: sig[w] = sig[a]
            elif tt == [1,1,0,0]: sig[w] = {not p: v for p, v in sig[a].items()}
            elif tt == [0,1,0,1]: sig[w] = sig[b]
            else: sig[w] = {not p: v for p, v in sig[b].items()}
        else: raise Exception('const')
    outs = [get(o, True) for o in d['outputs']]
    return c.g, outs

def report(n, w, gates, outs, tg=None):
    N = n * w
    if tg is None: tg = targets(n, w)
    val = tts(N, gates); ok = sorts(val, outs, tg)
    M0, dr = drops(N, gates, outs, masks(n, w), val)
    return ok, M0, dr
