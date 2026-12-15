"""PLACE recursion experiments: constructions (E1 rank advice), restrictions, alive/dead/overlap counts.
Layout (Place.lean): key i bit t (t=0 MSB) = var i*w+t ; advice block i bit u (u=0 MSB) = var n*w+i*b+u.
usage: python3 place_rec.py [verify|table]"""
import sys, random, itertools
AND, OR, XOR, ANDN, XNOR = (0,0,0,1), (0,1,1,1), (0,1,1,0), (0,0,1,0), (1,0,0,1)
class B:
    def __init__(s, N): s.N = N; s.g = []
    def gate(s, a, b, op): s.g.append((a, b, op)); return s.N + len(s.g) - 1
    def ev(s, x, mask):          # bit-parallel: x = list of ints (one per input), mask = all-ones
        v = list(x)
        for a, b, op in s.g:
            A, Bv = v[a], v[b]; r = 0
            for k in range(4):
                if op[k]: r |= (A if k >> 1 else ~A & mask) & (Bv if k & 1 else ~Bv & mask)
            v.append(r)
        return v
def swap(c, a, b, s):   # 4 gates
    d = c.gate(a, b, XOR); t = c.gate(s, d, AND); return c.gate(a, t, XOR), c.gate(b, t, XOR)
def gt_ripple(c, a, b):  # a>b over bit lists MSB first; 4 gates/bit (1 for the last-reached bit)
    g = c.gate(a[-1], b[-1], ANDN)
    for i in range(len(a) - 2, -1, -1):
        d = c.gate(a[i], b[i], XOR); e = c.gate(a[i], g, XOR); m = c.gate(d, e, AND); g = c.gate(g, m, XOR)
    return g
# ---- sub-builders: take lists of signals, return output signal lists --------------------------
def decode(c, bits):     # one-hot of an MSB-first bit list; AND of literals, shared prefix
    cur = {(): None}; outs = [None]
    # build recursively: outs[v] = AND of literals
    def lit(bit, val, acc):
        if acc is None: return ('lit', bit, val)
        return None
    # simple: enumerate values; AND with negations via ANDN/AND/NOR-like ops; share by prefix
    NOR = (1,0,0,0)
    pref = {(): None}
    for pos, bit in enumerate(bits):
        new = {}
        for k, acc in pref.items():
            for val in (0, 1):
                if acc is None: new[k + (val,)] = ('l', bit, val)
                else:
                    a = acc
                    if a[0] == 'l':   # literal
                        ia, va = a[1], a[2]
                        op = {(1,1): AND, (1,0): ANDN, (0,1): (0,1,0,0), (0,0): NOR}[(va, val)]
                        new[k + (val,)] = ('w', c.gate(ia, bit, op))
                    else:
                        op = AND if val else ANDN
                        new[k + (val,)] = ('w', c.gate(a[1], bit, op))
        pref = new
    out = []
    for v in range(1 << len(bits)):
        k = tuple((v >> (len(bits) - 1 - j)) & 1 for j in range(len(bits))); out.append(pref[k])
    return out
def place_mux(c, X, A):   # X[i]=list of w sigs (MSB first), A[i]=list of b sigs; returns n lists of w sigs (output r)
    n, w = len(X), len(X[0]); b = len(A[0]); P = []
    for i in range(n):
        d = decode(c, A[i]) if b > 1 else [('l', A[i][0], 0), ('l', A[i][0], 1)]
        P.append([x[1] if x[0] == 'w' else None for x in d])
        for r, x in enumerate(d):
            if x[0] == 'l':  # b==1 literal: materialise with one gate (a^0 style): use ANDN/AND with itself
                P[i][r] = c.gate(x[1], x[1], AND if x[2] else (1,0,0,0))
    out = []
    for r in range(n):
        row = []
        for t in range(w):
            acc = c.gate(P[0][r], X[0][t], AND)
            for i in range(1, n): acc = c.gate(acc, c.gate(P[i][r], X[i][t], AND), OR)
            row.append(acc)
        out.append(row)
    return out
def oem_pairs(n):  # Batcher odd-even merge sort comparators (n power of 2)
    res = []
    def merge(lo, hi, r):
        step = r * 2
        if step < hi - lo:
            merge(lo, hi, step); merge(lo + r, hi, step)
            for i in range(lo + r, hi - r, step): res.append((i, i + r))
        else: res.append((lo, lo + r))
    def sort(lo, hi):
        if hi - lo >= 1:
            mid = lo + (hi - lo) // 2; sort(lo, mid); sort(mid + 1, hi); merge(lo, hi, 1)
    sort(0, n - 1); return res
def place_rank_net(c, X, A):  # Batcher on (rank,key) comparing RANK; swap rank+key
    n = len(X); items = [list(X[i]) + list(A[i]) for i in range(n)]; w = len(X[0])
    for i, j in oem_pairs(n):
        g = gt_ripple(c, items[i][w:], items[j][w:])   # rank_i > rank_j -> swap
        for k in range(len(items[i])): items[i][k], items[j][k] = swap(c, items[i][k], items[j][k], g)
    return [it[:w] for it in items]
def sorter_keys(c, X, A):     # Batcher on keys, advice ignored
    n = len(X); items = [list(x) for x in X]
    for i, j in oem_pairs(n):
        g = gt_ripple(c, items[i], items[j])
        for k in range(len(items[i])): items[i][k], items[j][k] = swap(c, items[i][k], items[j][k], g)
    return items
def benes4(c, X, A):   # Benes(4), controls = SOP over decoded one-hot advice (valid on all permutations)
    n, w = 4, len(X[0]); D = [decode(c, A[i]) for i in range(4)]
    D = [[x[1] for x in d] for d in D]
    # switches: s0(0,1) s1(2,3) in; m0 (lines0,2) m1 (lines1,3) middle; o0(0,1) o1(2,3) out. find controls per perm
    def run(cfg, perm_in):  # perm_in: list of items at lines; returns lines after network
        l = list(perm_in); s0, s1, m0, m1, o0, o1 = cfg
        if s0: l[0], l[1] = l[1], l[0]
        if s1: l[2], l[3] = l[3], l[2]
        l = [l[0], l[2], l[1], l[3]]           # top subnet = lines 0,1 ; bottom = 2,3 after unshuffle
        if m0: l[0], l[1] = l[1], l[0]
        if m1: l[2], l[3] = l[3], l[2]
        l = [l[0], l[2], l[1], l[3]]
        if o0: l[0], l[1] = l[1], l[0]
        if o1: l[2], l[3] = l[3], l[2]
        return l
    ctrl = [[] for _ in range(6)]
    for perm in itertools.permutations(range(4)):   # perm[i]=rank of item i ; want line r = item with rank r
        for cfg in itertools.product((0, 1), repeat=6):
            if run(cfg, list(range(4))) == [perm.index(r) for r in range(4)]: break
        else: raise SystemExit('no cfg')
        term = c.gate(D[0][perm[0]], D[1][perm[1]], AND); term = c.gate(term, D[2][perm[2]], AND)
        for k in range(6):
            if cfg[k]: ctrl[k].append(term)
    S = []
    for k in range(6):
        if not ctrl[k]: S.append(None); continue
        acc = ctrl[k][0]
        for t in ctrl[k][1:]: acc = c.gate(acc, t, OR)
        S.append(acc)
    l = [list(x) for x in X]
    def sw(i, j, s):
        if s is None: return
        for t in range(w): l[i][t], l[j][t] = swap(c, l[i][t], l[j][t], s)
    sw(0, 1, S[0]); sw(2, 3, S[1]); l = [l[0], l[2], l[1], l[3]]
    sw(0, 1, S[2]); sw(2, 3, S[3]); l = [l[0], l[2], l[1], l[3]]
    sw(0, 1, S[4]); sw(2, 3, S[5]); return l
def half_benes(c, X, A, base):  # ONLY valid on the R1 family: swap layer (control = key top bit) + 2 sub-PLACE
    n, w, b = len(X), len(X[0]), len(A[0]); L, U, LA, UA = [], [], [], []
    for i in range(n // 2):
        s = X[2 * i][0]; lo, up = [], []
        for src, dst in ((X, None),):
            pass
        xl, xu, al, au = [], [], [], []
        for t in range(1, w): a_, b_ = swap(c, X[2 * i][t], X[2 * i + 1][t], s); xl.append(a_); xu.append(b_)
        for u in range(1, b): a_, b_ = swap(c, A[2 * i][u], A[2 * i + 1][u], s); al.append(a_); au.append(b_)
        L.append(xl); U.append(xu); LA.append(al); UA.append(au)
    # note: s=1 means even key has top bit 1 (upper): swap puts odd key into L. correct.
    oL = place_mux(c, L, LA) if base == 'mux' else place_rank_net(c, L, LA)
    oU = place_mux(c, U, UA) if base == 'mux' else place_rank_net(c, U, UA)
    return [[('c', 0)] + r for r in oL] + [[('c', 1)] + r for r in oU]
def build(name, n, w):
    b = max(1, (n - 1).bit_length()); N = n * w + n * b; c = B(N)
    X = [[i * w + t for t in range(w)] for i in range(n)]; A = [[n * w + i * b + u for u in range(b)] for i in range(n)]
    f = {'mux': place_mux, 'ranknet': place_rank_net, 'sorter': sorter_keys, 'benes4': benes4,
         'half_mux': lambda c, X, A: half_benes(c, X, A, 'mux'), 'half_rank': lambda c, X, A: half_benes(c, X, A, 'rank')}[name]
    out = f(c, X, A); return c, [s for r in out for s in r], (n, w, b)
# ---- verification on promise samples ------------------------------------------------------------
def promise_sample(n, w, rng, keys=None, ties=True):
    b = max(1, (n - 1).bit_length())
    xs = keys or [rng.randrange(1 << (rng.choice([1, w]))) if ties else rng.randrange(1 << w) for _ in range(n)]
    order = sorted(range(n), key=lambda i: (xs[i], rng.random()))
    rank = [0] * n
    for r, i in enumerate(order): rank[i] = r
    bits = [(x >> (w - 1 - t)) & 1 for x in xs for t in range(w)] + [(rk >> (b - 1 - u)) & 1 for rk in rank for u in range(b)]
    return xs, bits
def check_promise(xs, bits, n, w, b):
    rk = [int(''.join(map(str, bits[n * w + i * b:n * w + (i + 1) * b])), 2) for i in range(n)]
    return sorted(rk) == list(range(n)) and all(xs[i] <= xs[j] for i in range(n) for j in range(n) if rk[i] < rk[j])
def outval(vals, sigs, w, k, bit):  # sample k value of a signal
    s = sigs
    return ((vals[s] >> k) & 1) if isinstance(s, int) else s[1]
def verify(name, n, w, S=200, rng=None, family=None):
    rng = rng or random.Random(1); c, outs, (n, w, b) = build(name, n, w)
    samples = [family(n, w, rng) if family else promise_sample(n, w, rng) for _ in range(S)]
    N = n * w + n * b; mask = (1 << S) - 1
    x = [sum(samples[k][1][v] << k for k in range(S)) for v in range(N)]; vals = c.ev(x, mask)
    for k in range(S):
        want = sorted(samples[k][0]); got = []
        for r in range(n):
            val = 0
            for t in range(w): val = 2 * val + outval(vals, outs[r * w + t], w, k, t)
            got.append(val)
        if got != want: return False
    return True
if __name__ == '__main__':
    for nm in ('mux', 'ranknet', 'sorter', 'benes4'):
        for n in ((4,) if nm == 'benes4' else (4, 8)):
            for w in (2, 3, 4):
                c, o, _ = build(nm, n, w); print(nm, n, w, len(c.g), verify(nm, n, w))
