"""The machine and its programs.

Machine: a tape of cells (each cell holds the wire currently carrying its bit) plus registers.
An instruction reads <= 4 cells/registers at addresses fixed by the program text (oblivious
schedule) and writes them back through a small fixed gate pattern.  Unrolling = emitting those
gate patterns in order; the result is a B2 circuit (circ.Circ) of size sum(instruction costs).

Instruction costs: LSB 1, MID 4 (carry mux), SWAP 4 per bit pair, ACC 1, CMPX1 2 (1-bit
compare-exchange = AND + OR), FA 5, HA 2.
"""
from circ import Circ


class Machine:
    def __init__(self, n, w):
        self.n, self.w = n, w
        self.c = Circ(n * w)
        self.tape = list(range(n * w))          # cell p holds wire tape[p]

    def cell(self, i, j): return i * self.w + j

    # ---- instructions
    def compare(self, i, k):
        """register c := [key i <= key k], scanning LSB first (lsb + mid*)"""
        c, w = self.c, self.w
        a, b = self.tape[self.cell(i, w - 1)], self.tape[self.cell(k, w - 1)]
        r = c.LE(a, b)
        for j in range(w - 2, -1, -1):
            a, b = self.tape[self.cell(i, j)], self.tape[self.cell(k, j)]
            # mux(a,b,r) = if a == b then r else b = b ^ ((a xnor b) & (r ^ b))
            e = c.XNOR(a, b)
            t = c.XOR(r, b)
            u = c.AND(e, t)
            r = c.XOR(b, u)
        return r

    def swap_if(self, i, k, le):
        """if not le: exchange keys i, k (bitwise, 4 gates per bit)"""
        c = self.c
        for j in range(self.w):
            pa, pb = self.cell(i, j), self.cell(k, j)
            a, b = self.tape[pa], self.tape[pb]
            t = c.XOR(a, b)
            u = c.ANDN(t, le)
            self.tape[pa] = c.XOR(a, u)
            self.tape[pb] = c.XOR(b, u)

    def cmpx(self, i, k):
        """compare-exchange: key i gets the smaller"""
        if self.w == 1:
            a, b = self.tape[i], self.tape[k]
            self.tape[i], self.tape[k] = self.c.AND(a, b), self.c.OR(a, b)
        else:
            self.swap_if(i, k, self.compare(i, k))

    def sorted_out(self):
        self.c.outputs = list(self.tape)
        return self.c


# ------------------------------------------------------------ comparator networks
def net_bubble(n):
    return [(m, m + 1) for r in range(n - 1) for m in range(n - 1 - r)]

def net_insertion(n):
    return [(m - 1, m) for i in range(1, n) for m in range(i, 0, -1)]

def net_selection(n):
    return [(i, k) for i in range(n) for k in range(i + 1, n)]

def net_oddeven_transposition(n):
    return [(m, m + 1) for r in range(n) for m in range(r % 2, n - 1, 2)]

def net_batcher(n):
    """Batcher odd-even merge sort, truncated to n (pairs with index >= n dropped)"""
    N = 1
    while N < n: N *= 2
    pairs = []
    p = 1
    while p < N:
        k = p
        while k >= 1:
            for j in range(k % p, N - k, 2 * k):
                for i in range(min(k, N - j - k)):
                    if (i + j) // (2 * p) == (i + j + k) // (2 * p):
                        pairs.append((i + j, i + j + k))
            k //= 2
        p *= 2
    return [(a, b) for a, b in pairs if b < n]

def net_bitonic_like_merge(n):
    """recursive halves + Batcher-style merge via insertion (for variety)"""
    if n <= 1: return []
    h = n // 2
    left = net_bitonic_like_merge(h)
    right = [(a + h, b + h) for a, b in net_bitonic_like_merge(n - h)]
    merge = []
    for i in range(h, n):           # insert each right element leftwards
        for m in range(i, 0, -1):
            merge.append((m - 1, m))
    return left + right + merge

NETWORKS = {
    'bubble': net_bubble, 'insertion': net_insertion, 'selection': net_selection,
    'oddeven_transposition': net_oddeven_transposition, 'batcher': net_batcher,
}

# Best known comparator counts (Knuth TAOCP 5.3.4 / Codish et al.) for reference only.
OPT_COMPARATORS = {2: 1, 3: 3, 4: 5, 5: 9, 6: 12, 7: 16, 8: 19, 9: 25, 10: 29, 11: 35, 12: 39}


def check_network(net, n):
    """0-1 principle"""
    for x in range(1 << n):
        v = [(x >> i) & 1 for i in range(n)]
        for a, b in net:
            if v[a] > v[b]: v[a], v[b] = v[b], v[a]
        if any(v[i] > v[i + 1] for i in range(n - 1)):
            return False
    return True


def sorter_from_network(n, w, net):
    M = Machine(n, w)
    for a, b in net:
        M.cmpx(a, b)
    return M.sorted_out()


def checker_ripple(n, w):
    M = Machine(n, w)
    acc = None
    for i in range(n - 1):
        if w == 1:
            r = M.c.LE(M.tape[i], M.tape[i + 1])
        else:
            r = M.compare(i, i + 1)
        acc = r if acc is None else M.c.AND(acc, r)
    M.c.outputs = [acc]
    return M.c


# ------------------------------------------------------------ one-bit sorters by counting
def fa(c, x, y, z):
    """full adder, 5 gates: (sum, carry)"""
    t = c.XOR(x, y)
    s = c.XOR(t, z)
    u = c.AND(t, z)
    v = c.AND(x, y)
    return s, c.OR(u, v)

def ha(c, x, y):
    return c.XOR(x, y), c.AND(x, y)


def weight_bits(c, xs):
    """column compression (Wallace/Dadda style): returns weight as list of bit wires LSB first"""
    cols = [list(xs)]
    i = 0
    while i < len(cols):
        col = cols[i]
        while len(col) > 1:
            if len(cols) <= i + 1: cols.append([])
            if len(col) >= 3:
                x, y, z = col.pop(0), col.pop(0), col.pop(0)
                s, cy = fa(c, x, y, z)
            else:
                x, y = col.pop(0), col.pop(0)
                s, cy = ha(c, x, y)
            col.append(s)
            cols[i + 1].append(cy)
        i += 1
    return [col[0] if col else None for col in cols]


def thresholds_from_bits(c, bits, n):
    """T_k = [weight >= k] for k = 1..n from binary weight bits (LSB first), recursively on the
    top bit:  k <= 2^t : T_k = top | low_k ;  k > 2^t : T_k = top & low_{k-2^t}."""
    memo = {}

    def T(t, k):
        """[ (bits[0..t]) >= k ] for 1 <= k, as wire, or None for constant false, 'T' for true"""
        if k <= 0: return 'T'
        if k > (1 << (t + 1)) - 1: return None
        key = (t, k)
        if key in memo: return memo[key]
        top = bits[t]
        half = 1 << t
        if t == 0:
            r = top if k == 1 else None
        elif k <= half:
            low = T(t - 1, k)
            r = top if low is None else (c.OR(top, low) if low != 'T' else 'T')
        else:
            low = T(t - 1, k - half)
            r = None if low is None else (top if low == 'T' else c.AND(top, low))
        memo[key] = r
        return r

    t = len(bits) - 1
    return [T(t, k) for k in range(1, n + 1)]


def sorter_1bit_counting(n):
    """sort n one-bit keys ascending: output i (0-based) = [weight >= n - i]"""
    c = Circ(n)
    bits = weight_bits(c, list(range(n)))
    ths = thresholds_from_bits(c, bits, n)
    c.outputs = [ths[n - 1 - i] for i in range(n)]
    return c




# ------------------------------------------------------------ better comparators
# SAT-optimal 9-gate SORT(2,2) (from data/search/construct.py): inputs 0,1 = key A (MSB, LSB),
# 2,3 = key B; outputs = min (2 bits), max (2 bits).
S22 = [[0, 2, [0, 1, 1, 1]], [1, 3, [0, 1, 1, 0]], [0, 4, [0, 1, 1, 0]], [1, 6, [0, 0, 1, 0]],
       [2, 6, [0, 0, 1, 0]], [0, 8, [0, 1, 1, 0]], [3, 9, [0, 0, 1, 0]], [7, 10, [0, 1, 1, 1]],
       [5, 11, [0, 1, 1, 0]]]
S22o = [8, 12, 4, 11]


def cmpx_box22(M, i, k):
    c = M.c
    m = {0: M.tape[M.cell(i, 0)], 1: M.tape[M.cell(i, 1)], 2: M.tape[M.cell(k, 0)], 3: M.tape[M.cell(k, 1)]}
    for idx, (x, y, tt) in enumerate(S22):
        m[4 + idx] = c.gate(m[x], m[y], tt)
    M.tape[M.cell(i, 0)], M.tape[M.cell(i, 1)] = m[S22o[0]], m[S22o[1]]
    M.tape[M.cell(k, 0)], M.tape[M.cell(k, 1)] = m[S22o[2]], m[S22o[3]]


def cmpx_shared(M, i, k):
    """7w-3 gates: LSB-first carry comparison sharing d_j = a_j xor b_j with the swap;
    MSBs by AND/OR."""
    c, w = M.c, M.w
    if w == 1:
        return M.cmpx(i, k)
    A = [M.tape[M.cell(i, j)] for j in range(w)]
    B = [M.tape[M.cell(k, j)] for j in range(w)]
    d = {}
    r = c.LE(A[w - 1], B[w - 1])
    d[w - 1] = c.XOR(A[w - 1], B[w - 1])
    for j in range(w - 2, -1, -1):
        d[j] = c.XOR(A[j], B[j])
        t = c.XOR(r, B[j])
        u = c.ANDN(t, d[j])         # (r ^ b) & !d   -> mux(a,b,r) = b ^ u
        r = c.XOR(B[j], u)
    M.tape[M.cell(i, 0)] = c.AND(A[0], B[0])
    M.tape[M.cell(k, 0)] = c.OR(A[0], B[0])
    for j in range(1, w):
        e = c.ANDN(d[j], r)         # swap needed: d & !le
        M.tape[M.cell(i, j)] = c.XOR(A[j], e)
        M.tape[M.cell(k, j)] = c.XOR(B[j], e)


def sorter_net(n, w, net, comparator='auto'):
    M = Machine(n, w)
    for a, b in net:
        if w == 1 or comparator == 'generic':
            M.cmpx(a, b)
        elif w == 2 and comparator in ('auto', 'box'):
            cmpx_box22(M, a, b)
        elif comparator == 'shared':
            cmpx_shared(M, a, b)
        else:
            cmpx_tie(M, a, b)
    return M.sorted_out()


# ------------------------------------------------------------ recursive FA one-bit sorter
def thermo_rec(c, xs):
    """thermometer code of the weight of xs: list T[1..len] (index 0 = T_1), recursively:
    one chain of full adders gives parity s and carries; T_{2m} = T'_m, T_{2m+1} = T'_{m+1} | (s & T'_m)."""
    n = len(xs)
    if n == 1: return [xs[0]]
    if n == 2: return [c.OR(xs[0], xs[1]), c.AND(xs[0], xs[1])]
    xs = list(xs)
    carries = []
    s = xs[0]
    rest = xs[1:]
    while len(rest) >= 2:
        s, cy = fa(c, s, rest[0], rest[1]); carries.append(cy); rest = rest[2:]
    if rest:
        s, cy = ha(c, s, rest[0]); carries.append(cy)
    Tp = thermo_best(c, carries)
    C = len(carries)
    T = []
    for k in range(1, n + 1):
        m = k // 2
        if k % 2 == 0:
            T.append(Tp[m - 1])
        else:
            hi = Tp[m] if m < C else None           # T'_{m+1}
            lo = Tp[m - 1] if m >= 1 else 'T'       # T'_m
            sl = s if lo == 'T' else c.AND(s, lo)
            T.append(sl if hi is None else c.OR(hi, sl))
    return T


def thermo_net(c, xs):
    v = list(xs)
    for a, b in net_batcher(len(v)):
        v[a], v[b] = c.AND(v[a], v[b]), c.OR(v[a], v[b])
    return v[::-1]                      # descending = thermometer T_1..T_m


_cost = {}
def thermo_cost(m, how):
    c = Circ(m)
    (thermo_net if how == 'net' else thermo_rec)(c, list(range(m)))
    return c.size


def thermo_best(c, xs):
    m = len(xs)
    if m not in _cost:
        _cost[m] = 'net' if thermo_cost(m, 'net') <= thermo_cost(m, 'fa') else 'fa'
    return (thermo_net if _cost[m] == 'net' else thermo_rec)(c, xs)


def sorter_1bit_fa(n):
    c = Circ(n)
    T = thermo_rec(c, list(range(n)))
    c.outputs = [T[n - 1 - i] for i in range(n)]
    return c


def sorter_1bit_hybrid(n, base=4):
    """thermometer by networks for blocks of <= base bits, merged by FA recursion on top"""
    return sorter_1bit_fa(n)


def thermo_pair(c, xs):
    """even split: FA chain over xs[:-1] gives parity s and carries; (x, s) taken as a sorted pair
    a = x|s, b = x&s; T_{2m} = T'_m | (b & T'_{m-1}), T_{2m+1} = T'_{m+1} | (a & T'_m)."""
    n = len(xs)
    if n <= 2: return thermo_net(c, xs)
    s = xs[0]; rest = list(xs[1:-1]); carries = []
    while len(rest) >= 2:
        s, cy = fa(c, s, rest[0], rest[1]); carries.append(cy); rest = rest[2:]
    if rest:
        s, cy = ha(c, s, rest[0]); carries.append(cy)
    x = xs[-1]
    a, b = c.OR(x, s), c.AND(x, s)
    Tp = thermo_best(c, carries)
    C = len(carries)
    def tp(m):
        if m <= 0: return 'T'
        return Tp[m - 1] if m <= C else None
    T = []
    for k in range(1, n + 1):
        m = k // 2
        hi, lo, sel = (tp(m), tp(m - 1), b) if k % 2 == 0 else (tp(m + 1), tp(m), a)
        sl = None if lo is None else (sel if lo == 'T' else c.AND(sel, lo))
        if hi == 'T': T.append('T')
        elif hi is None: T.append(sl)
        elif sl is None: T.append(hi)
        else: T.append(c.OR(hi, sl))
    return T


THERMO = {'net': thermo_net, 'fa': thermo_rec, 'pair': thermo_pair}


def thermo_best(c, xs):
    m = len(xs)
    if m not in _cost:
        best = None
        for how, f in THERMO.items():
            cc = Circ(m)
            f(cc, list(range(m)))
            if best is None or cc.size < best[0]: best = (cc.size, how)
        _cost[m] = best[1]
    return THERMO[_cost[m]](c, xs)


def sorter_1bit_best(n):
    c = Circ(n)
    T = thermo_best(c, list(range(n)))
    c.outputs = [T[n - 1 - i] for i in range(n)]
    return c


# ------------------------------------------------------------ 2-bit checker (CheckerTwo.lean trick)
def checker_k2(n):
    """w = 2. Key i = (h_i, l_i); t_i = l_i & !l_{i+1}. k_{i-1} <= k_i <= k_{i+1} iff the 1-bit sequence
    h_{i-1}, h_i ^ t_{i-1}, h_i ^ t_i, h_{i+1} is sorted: 9 gates per two comparisons.  Blocks on
    (0,1,2), (2,3,4), ... joined by AND; a leftover single comparison costs 5."""
    c = Circ(2 * n)
    h = lambda i: 2 * i
    l = lambda i: 2 * i + 1
    parts = []
    i = 0
    while i + 2 <= n - 1:
        t1 = c.ANDN(l(i), l(i + 1)); t2 = c.ANDN(l(i + 1), l(i + 2))
        u = c.XOR(h(i + 1), t1); v = c.XOR(h(i + 1), t2)
        a = c.LE(h(i), u); b = c.LE(u, v); d = c.LE(v, h(i + 2))
        parts.append(c.AND(c.AND(a, b), d))
        i += 2
    if i + 1 == n - 1:                       # one comparison left: k_i <= k_{i+1}
        t = c.ANDN(l(i), l(i + 1)); u = c.XOR(h(i), t)
        parts.append(c.AND(c.LE(h(i), u), c.LE(u, h(i + 1))))
    acc = parts[0]
    for p in parts[1:]:
        acc = c.AND(acc, p)
    c.outputs = [acc]
    return c


def cmpx_tie(M, i, k):
    """7w-4 gates (w >= 2), from the two-key lead's annealed circuits: compute s = [key_i > key_k]
    with ties as don't-cares (LSB carry = !b_lsb, free), carry s_j = gt_j | (eq_j & s_{j+1}) in 3 gates
    per bit given d_j = a_j ^ b_j; swap mask e_j = s & d_j, except e_MSB = gt_MSB (shared);
    a' = a ^ e, b' = b ^ e."""
    c, w = M.c, M.w
    if w == 1:
        return M.cmpx(i, k)
    A = [M.tape[M.cell(i, j)] for j in range(w)]
    B = [M.tape[M.cell(k, j)] for j in range(w)]
    d = [c.XOR(A[j], B[j]) for j in range(w)]
    s = None                                  # s = !b_lsb, folded into the first carry gate
    gt0 = None
    for j in range(w - 2, -1, -1):
        gt = c.ANDN(A[j], B[j])               # a_j & !b_j
        t = c.gate(B[w - 1], d[j], [1, 0, 0, 0]) if s is None else c.ANDN(s, d[j])  # s & !d_j
        s = c.OR(gt, t)
        if j == 0: gt0 = gt
    for j in range(w):
        e = gt0 if j == 0 else c.AND(s, d[j])
        M.tape[M.cell(i, j)] = c.XOR(A[j], e)
        M.tape[M.cell(k, j)] = c.XOR(B[j], e)


# ------------------------------------------------------------ side-basis friendly variants
def compare_maj(M, i, k, exact=True):
    """[key_i <= key_k] LSB-first with majority carry c' = maj(!a, b, c) built from AND/OR gates only
    (t1 = !a & b, t2 = !a | b, c' = t1 | (c & t2)); exact=False lets ties be don't-cares (LSB: c = b)."""
    c, w = M.c, M.w
    a, b = M.tape[M.cell(i, w - 1)], M.tape[M.cell(k, w - 1)]
    r = c.LE(a, b) if exact else b
    for j in range(w - 2, -1, -1):
        a, b = M.tape[M.cell(i, j)], M.tape[M.cell(k, j)]
        t1 = c.gate(a, b, [0, 1, 0, 0])      # !a & b
        t2 = c.LE(a, b)                      # !a | b
        t3 = c.AND(r, t2)
        r = c.OR(t1, t3)
    return r

def checker_maj(n, w):
    M = Machine(n, w)
    acc = None
    for i in range(n - 1):
        r = compare_maj(M, i, i + 1)
        acc = r if acc is None else M.c.AND(acc, r)
    M.c.outputs = [acc]
    return M.c

def cmpx_mux(M, i, k):
    """XOR-free compare-exchange: majority-carry comparison (ties don't-care), then per bit
    min = le ? a : b, max = le ? b : a as AND/OR muxes."""
    c, w = M.c, M.w
    if w == 1: return M.cmpx(i, k)
    le = compare_maj(M, i, k, exact=False)
    for j in range(w):
        pa, pb = M.cell(i, j), M.cell(k, j)
        a, b = M.tape[pa], M.tape[pb]
        M.tape[pa] = c.OR(c.AND(a, le), c.ANDN(b, le))
        M.tape[pb] = c.OR(c.AND(b, le), c.ANDN(a, le))

def cmpx_andmin(M, i, k):
    """AND-count-minimal compare-exchange: 2w - 1 AND-class gates (XOR free). Comparison with ties
    don't-care: LSB carry r = b (free), then r = b ^ ((a xnor b) & (r ^ b)) (1 AND per bit);
    swap mask e_j = d_j & !r (1 AND per bit); a' = a ^ e, b' = b ^ e."""
    c, w = M.c, M.w
    if w == 1: return M.cmpx(i, k)
    A = [M.tape[M.cell(i, j)] for j in range(w)]
    B = [M.tape[M.cell(k, j)] for j in range(w)]
    d = [c.XOR(A[j], B[j]) for j in range(w)]
    r = B[w - 1]
    for j in range(w - 2, -1, -1):
        t = c.XOR(r, B[j])
        u = c.ANDN(t, d[j])
        r = c.XOR(B[j], u)
    for j in range(w):
        e = c.ANDN(d[j], r)
        M.tape[M.cell(i, j)] = c.XOR(A[j], e)
        M.tape[M.cell(k, j)] = c.XOR(B[j], e)

def sorter_with(n, w, net, cmp):
    M = Machine(n, w)
    for a, b in net: cmp(M, a, b)
    return M.sorted_out()
