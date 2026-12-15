"""B2 key-fixing gate elimination. Circuit = (n,w,gates=[[a,b,tt]],outputs); tt[2*va+vb]; wires 0..nw-1 inputs, pos i*w+j (j=0 MSB).
kill(S,k,c) = size(S) - size(simplified residual) after fixing key k to c^w; residual outputs = ranks 1..n-1 (c=0) or 0..n-2 (c=1)."""
import json, itertools, random, os
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')

def load(path):
    d = json.load(open(path)); n, w = d['n'], d['w']
    if d['gates'] and isinstance(d['gates'][0][0], list):          # newupper format [tt,a,b]
        g = [[a, b, t] for t, a, b in d['gates']]
    else: g = [list(x) for x in d['gates']]
    return dict(n=n, w=w, gates=g, outputs=list(d['outputs']))

def varsT(V):
    """truth tables of V variables as ints over 2^V rows; var p = bit p of row index"""
    M = 1 << V; full = (1 << M) - 1; out = []
    for p in range(V):
        t = 0
        for r in range(M):
            if (r >> p) & 1: t |= 1 << r
        out.append(t)
    return out, full

def evalc(C, ins, full):
    v = list(ins)
    for a, b, tt in C['gates']:
        x, y = v[a], v[b]; nx, ny = full ^ x, full ^ y; r = 0
        if tt[0]: r |= nx & ny
        if tt[1]: r |= nx & y
        if tt[2]: r |= x & ny
        if tt[3]: r |= x & y
        v.append(r)
    return v

_cache = {}
def expected(n, w):
    """expected output tables (ascending, key0-outputs first = rank 0 min) over all V vars"""
    V = n * w
    if (n, w) in _cache: return _cache[(n, w)]
    vt, full = varsT(V); exp = [0] * V
    for r in range(1 << V):
        ks = sorted(int(''.join(str((r >> (i * w + j)) & 1) for j in range(w)), 2) for i in range(n))
        for i in range(n):
            for j in range(w):
                if (ks[i] >> (w - 1 - j)) & 1: exp[i * w + j] |= 1 << r
    _cache[(n, w)] = (vt, full, exp); return _cache[(n, w)]

def is_sorter(C):
    vt, full, exp = expected(C['n'], C['w']); v = evalc(C, vt, full)
    return [v[o] for o in C['outputs']] == exp

def live(C):
    N = C['n'] * C['w']; need = set(C['outputs']); L = 0
    for gi in range(len(C['gates']) - 1, -1, -1):
        if N + gi in need: need.add(C['gates'][gi][0]); need.add(C['gates'][gi][1])
    return [gi for gi in range(len(C['gates'])) if N + gi in need]

def size(C): return len(live(C))

def kill(C, k, c, detail=False):
    """returns kill (and optionally set of dead gate indices); functional-merge simplifier, free negations, +1 per node needed in both polarities / negated input / constant output"""
    n, w = C['n'], C['w']; N = n * w; Vp = (n - 1) * w
    vt, full = varsT(Vp)
    ins = []; q = 0
    for i in range(n):
        for j in range(w):
            if i == k: ins.append(full if c else 0)
            else: ins.append(vt[q]); q += 1
    v = evalc(C, ins, full)
    LV = live(C)
    # canonical node per function class (up to complement). rep: tt(norm: bit0 =0) -> id
    canon = {0: ('const',)}
    for p in range(Vp): canon.setdefault(vt[p], ('in', p))   # vt[p] has bit0 = 0 (row 0 all zeros)
    keep = {}   # gate wire -> canonical key
    gate_of = {}  # canonical key -> gate idx first computing it
    for gi in LV:
        t = v[N + gi]; tn = t if not (t & 1) else full ^ t
        if tn in canon: continue
        canon[tn] = ('g', gi)
    # nodes needed: cone of residual outputs, through canonical gates; a canonical gate g needs its original fanins' canonical nodes
    outs = C['outputs']
    res = outs[w:] if c == 0 else outs[:len(outs) - w]
    def cn(wire):
        t = v[wire]; tn = t if not (t & 1) else full ^ t
        return canon[tn], bool(t & 1)
    need = set(); stack = []; pol = {}
    for o in res:
        nd, ng = cn(o); pol.setdefault(nd, set()).add(ng)
        stack.append(nd)
    extra = 0
    while stack:
        nd = stack.pop()
        if nd in need: continue
        need.add(nd)
        if nd[0] == 'g':
            a, b, _ = C['gates'][nd[1]]
            for x in (a, b):
                m, _ng = cn(x); stack.append(m)
    gates_n = sum(1 for x in need if x[0] == 'g')
    for nd, ps in pol.items():
        if nd[0] == 'const': extra += 1
        elif nd[0] == 'in' and True in ps: extra += 1
        elif nd[0] == 'g' and len(ps) == 2: extra += 1
    simp = gates_n + extra
    kl = len(LV) - simp
    if detail:
        deadg = [gi for gi in LV if ('g', gi) not in need]
        return kl, deadg
    return kl

def profile(C):
    n = C['n']
    return {(k, c): kill(C, k, c) for k in range(n) for c in (0, 1)}

def maxkill(C): return max(profile(C).values())

# ---------- constructed circuits ----------
class Builder:
    def __init__(s, n, w): s.n, s.w, s.N = n, w, n * w; s.gates = []
    def g(s, a, b, tt): s.gates.append([a, b, list(tt)]); return s.N + len(s.gates) - 1
AND=[0,0,0,1]; OR=[0,1,1,1]; XOR=[0,1,1,0]; XNOR=[1,0,0,1]; ANDN=[0,0,1,0]; NANDN=[0,1,0,0]; LE=[1,1,0,1]; GE=[1,0,1,1]

def ripple_cmp(B, A, Bw, xor_mask=False):
    """7w-3 ripple comparator: returns (min bits, max bits) given wire lists MSB first"""
    w = len(A); d = [B.g(A[j], Bw[j], XOR) for j in range(w)]
    gt = A[w - 1]                                              # chain from LSB; state used only AND d_j
    for j in range(w - 2, -1, -1):
        t = B.g(A[j], gt, XOR); t = B.g(d[j], t, AND); gt = B.g(gt, t, XOR)
    p = [B.g(gt, d[j], AND) for j in range(w)]
    mn = [B.g(A[j], p[j], XOR) for j in range(w)]; mx = [B.g(Bw[j], p[j], XOR) for j in range(w)]
    return mn, mx

def net_circuit(n, w, pairs, cmpf=ripple_cmp):
    B = Builder(n, w); wires = [[i * w + j for j in range(w)] for i in range(n)]
    for (i, j) in pairs:
        mn, mx = cmpf(B, wires[i], wires[j]); wires[i], wires[j] = mn, mx
    return dict(n=n, w=w, gates=B.gates, outputs=[x for key in wires for x in key])

NETS = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]}
