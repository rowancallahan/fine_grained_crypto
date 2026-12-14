"""Doubling-overlap measurements.  Circuit = dict(n, W, gates=[(a,b,op)], outputs=[wires] or None).
Wires: -1 const 0; 0..V-1 variables (var i*W+j = bit j of key i, j=0 MSB); V+t gate t.  op = 4-bit int,
bit (2*va+vb) is the output (so XOR=0b0110=6, AND=8, OR=14).  Keys: high half = bits 0..w-1, low half = bits w..2w-1, W=2w.
Truth tables: numpy uint8 over all 2^V assignments, variable v = bit (V-1-v) of the index."""
import numpy as np, json, random, itertools, os
AND, OR, XOR, ANDN = 8, 14, 6, 4          # ANDN = a & ~b  (bit(2*1+0)=bit2)
HERE = os.path.dirname(os.path.abspath(__file__))

def op4(t): return sum(b << i for i, b in enumerate(t))   # tuple (f00,f01,f10,f11) -> int (bit 2a+b)

def tables(c):
    V = c['n'] * c['W']; S = 1 << V; r = np.arange(S)
    T = np.zeros((V + len(c['gates']), S), np.uint8)
    for v in range(V): T[v] = (r >> (V - 1 - v)) & 1
    for t, (a, b, op) in enumerate(c['gates']):
        A = T[a] if a >= 0 else 0; B = T[b] if b >= 0 else 0
        T[V + t] = (op >> (2 * A + B)) & 1
    return T

def canon(T):
    return [bytes(x) for x in (T ^ T[:, :1])]

def full_targets(n, W):
    """sorter outputs, row index i*W+j (key i ascending, bit j MSB first)"""
    V = n * W; S = 1 << V; r = np.arange(S)
    keys = np.zeros((n, S), np.int64)
    for i in range(n):
        for j in range(W): keys[i] |= ((r >> (V - 1 - (i * W + j))) & 1) << (W - 1 - j)
    keys.sort(axis=0)
    out = np.zeros((n * W, S), np.uint8)
    for i in range(n):
        for j in range(W): out[i * W + j] = (keys[i] >> (W - 1 - j)) & 1
    return out

class Ctx:
    """per (n,W): restriction index arrays and targets"""
    def __init__(s, n, W):
        s.n, s.W, s.w, s.V = n, W, W // 2, n * W
        V, w = s.V, s.w
        s.full = full_targets(n, W)
        s.ckeys_full = [bytes(x ^ x[0]) for x in s.full]
        s.rest = {}
        for name, fixed in (('L0', {i * W + j: 0 for i in range(n) for j in range(w, W)}),
                            ('H0', {i * W + j: 0 for i in range(n) for j in range(w)}),
                            ('H1', {i * W + j: 1 for i in range(n) for j in range(w)})):
            free = [v for v in range(V) if v not in fixed]; m = len(free)
            R = np.arange(1 << m); idx = np.zeros(1 << m, np.int64)
            for k, v in enumerate(free): idx |= ((R >> (m - 1 - k)) & 1) << (V - 1 - v)
            for v, b in fixed.items(): idx |= b << (V - 1 - v)
            s.rest[name] = (free, idx)
        s.outpos = {'L0': [i * W + j for i in range(n) for j in range(w)],
                    'H0': [i * W + j for i in range(n) for j in range(w, W)],
                    'H1': [i * W + j for i in range(n) for j in range(w, W)]}
        s.vkeys = canon(np.array([[(x >> (V - 1 - v)) & 1 for x in range(1 << V)] for v in range(V)], np.uint8))

def has_sorter(ctx, T):
    """all full sorter outputs present among wires (up to complement)"""
    ks = set(canon(T))
    return all(k in ks for k in ctx.ckeys_full)

def exact_outputs(ctx, c, T):
    return c.get('outputs') is not None and all(np.array_equal(T[o], ctx.full[p]) for p, o in enumerate(c['outputs']))

def analyze(ctx, c, T=None, detail=False):
    V = ctx.V; T = tables(c) if T is None else T
    G = T[V:]
    keys = canon(G)
    triv0 = {bytes(np.zeros(T.shape[1], np.uint8))} | set(ctx.vkeys)
    cls = {}
    for g, k in enumerate(keys):
        if k not in triv0 and k not in cls: cls[k] = g
    N = len(cls)
    res = {'N': N}
    nt = {}
    for name, (free, idx) in ctx.rest.items():
        Tr = T[:, idx]
        Cr = canon(Tr)
        triv = {bytes(np.zeros(Tr.shape[1], np.uint8))} | {Cr[v] for v in free}
        img = {}
        for k, g in cls.items():
            kr = Cr[V + g]
            img[k] = None if kr in triv else kr
        nt[name] = img
        res['N_' + name] = len({x for x in img.values() if x is not None})
        res['m_' + name] = sum(x is not None for x in img.values()) - res['N_' + name]   # merges
        # residual contains exact sorter outputs?
        tgt = [bytes(ctx.full[p][idx] ^ ctx.full[p][idx][0]) for p in ctx.outpos[name]]
        ks = set(Cr)
        res['ok_' + name] = all(t in ks for t in tgt)
    for c_ in ('H0', 'H1'):
        both = only0 = onlyc = neither = 0
        for k in cls:
            a = nt['L0'][k] is not None; b = nt[c_][k] is not None
            if a and b: both += 1
            elif a: only0 += 1
            elif b: onlyc += 1
            else: neither += 1
        res['ov_' + c_] = dict(both=both, onlyL0=only0, onlyHc=onlyc, neither=neither)
        res['D_' + c_] = N - res['N_L0'] - res['N_' + c_]
    res['sorter'] = has_sorter(ctx, T)
    return res

# ---------------- builders
class B:
    def __init__(s, n, W): s.n, s.W, s.V = n, W, n * W; s.g = []
    def add(s, op, a, b): s.g.append((a, b, op)); return s.V + len(s.g) - 1
    def key(s, i): return [i * s.W + j for j in range(s.W)]
    def comparator(s, A, Bk, variant=0):
        """returns (min bits, max bits); ripple LSB-first compare; variant 0 xor-swap, 1 mux-swap"""
        W = len(A)
        t = [s.add(XOR, A[j], Bk[j]) for j in range(W)]
        gt = s.add(ANDN, A[W - 1], Bk[W - 1])
        for j in range(W - 2, -1, -1):
            u = s.add(XOR, A[j], gt); v = s.add(AND, u, t[j]); gt = s.add(XOR, v, gt)
        if variant == 0:
            p = [s.add(AND, gt, t[j]) for j in range(W)]
            return [s.add(XOR, A[j], p[j]) for j in range(W)], [s.add(XOR, Bk[j], p[j]) for j in range(W)]
        mn = []; mx = []
        for j in range(W):
            d = s.add(ANDN, A[j], gt); e = s.add(AND, Bk[j], gt); mn.append(s.add(OR, d, e))
            d2 = s.add(AND, A[j], gt); e2 = s.add(ANDN, Bk[j], gt); mx.append(s.add(OR, d2, e2))
        return mn, mx

NETS = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]}

def network(n, W, variant=0):
    b = B(n, W); keys = [b.key(i) for i in range(n)]
    for (i, j) in NETS[n]:
        keys[i], keys[j] = b.comparator(keys[i], keys[j], variant)
    return {'n': n, 'W': W, 'gates': b.g, 'outputs': [w for k in keys for w in k]}

def add_random(c, k, rng):
    g = list(c['gates']); V = c['n'] * c['W']
    for _ in range(k):
        L = V + len(g); a, b = rng.randrange(L), rng.randrange(L)
        if a == b: continue
        g.append((a, b, rng.choice([AND, OR, XOR, ANDN, 2, 1, 7, 9])))
    return dict(c, gates=g)

def from_plain(path):
    d = json.load(open(path))
    return {'n': d['n'], 'W': d['w'], 'gates': [(a, b, op4(o)) for o, a, b in d['gates']], 'outputs': d['outputs']}

def from_sort2(W, kind):
    d = json.load(open(os.path.join(HERE, f'sort2_{kind}.json')))[str(W)]
    return {'n': 2, 'W': W, 'gates': [(a, b, op4(o)) for a, b, o in d['gates']], 'outputs': d['outputs']}

def all_9(path=None):
    d = json.load(open(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json')))
    return [{'n': 2, 'W': 2, 'gates': [(a, b, op4(o)) for a, b, o in x['gates']], 'outputs': x['outputs']} for x in d]
