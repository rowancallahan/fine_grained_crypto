"""Catalogue of non-comparison sorting tricks as verified B2 circuits (kind 'sort', keys ascending).
Run: python tricks.py  -> tricks.json.  Every circuit is verified (exhaustive N<=16, else random+structured)."""
import sys, os, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from circ import Circ, simplify, verify
import programs as P

NS = list(range(2, 17)); WS = [1, 2, 3, 4, 8, 16]
CAP = 200_000
BEST_KNOWN = dict(zip(range(2, 17), [1, 3, 5, 9, 12, 16, 19, 25, 29, 35, 39, 45, 51, 56, 60]))
NET6 = [(0, 5), (1, 3), (2, 4), (1, 2), (3, 4), (0, 3), (2, 5), (0, 1), (2, 3), (4, 5), (1, 2), (3, 4)]
assert P.check_network(NET6, 6) and len(NET6) == 12


def checker_cost(n, w): return (n - 1) * (4 * w - 3) + (n - 2)
def lb_cost(n, w): return (4 * w - 1) * math.ceil(math.log2(math.factorial(n)))
def cmpx_cost(w): return 2 if w == 1 else 9 if w == 2 else 7 * w - 3


def keys_of(c, n, w): return [[i * w + j for j in range(w)] for i in range(n)]
def finish(c, keys):
    c.outputs = [x for k in keys for x in k]; return c


# ---------------------------------------------------------------- (a) comparator networks
def build_net(n, w, kind='best'):
    net = P.net_batcher(n)
    if kind == 'best' and n == 6: net = NET6
    return P.sorter_net(n, w, net), {}


# ---------------------------------------------------------------- (b) one-bit counting
def build_count1(n, w):
    assert w == 1
    return P.sorter_1bit_best(n), {}


# ---------------------------------------------------------------- routing by selectors
def partition_pass(c, keys, t, eq, route):
    """stable partition (bit t = 0 first) inside groups, group = maximal run with eq flags (eq[i] = positions
    i,i+1 same group; None = one group).  Counting: one-hot prefix-ones / suffix-zeros counters.
    Routing: out_p[r] = XOR_i sel[i][p] & key_i[r] for r in route.  Returns new keys and gate split."""
    n = len(keys); b = [k[t] for k in keys]
    g0 = c.size
    one, zero = c.CONST(1), c.CONST(0)
    # prefix ones O[i][q], q = 0..i
    O = [[one]]
    for i in range(n - 1):
        old, new = O[i], []
        for q in range(i + 2):
            if q == 0: m = c.ANDN(old[0], b[i])
            elif q == i + 1: m = c.AND(b[i], old[q - 1])
            else: m = c.XOR(old[q], c.AND(b[i], c.XOR(old[q], old[q - 1])))
            if eq is not None: m = c.LE(eq[i], m) if q == 0 else c.AND(eq[i], m)
            new.append(m)
        O.append(new)
    # suffix zeros Z[i][q], q = 0..n-1-i
    Z = [None] * n; Z[n - 1] = [one]
    for i in range(n - 1, 0, -1):
        old, new = Z[i], []
        for q in range(n - i + 1):
            if q == 0: m = c.AND(b[i], old[0])
            elif q == n - i: m = c.ANDN(old[q - 1], b[i])
            else: m = c.XOR(old[q - 1], c.AND(b[i], c.XOR(old[q], old[q - 1])))
            if eq is not None: m = c.LE(eq[i - 1], m) if q == 0 else c.AND(eq[i - 1], m)
            new.append(m)
        Z[i - 1] = new
    sel = [[None] * n for _ in range(n)]          # sel[i][p]
    for i in range(n):
        for p in range(n):
            if p < i: sel[i][p] = c.ANDN(O[i][i - p], b[i])
            elif p > i: sel[i][p] = c.AND(b[i], Z[i][p - i])
            else: sel[i][p] = c.OR(c.ANDN(O[i][0], b[i]), c.AND(b[i], Z[i][0]))
    g1 = c.size
    new = [list(k) for k in keys]
    for p in range(n):
        for r in route:
            acc = None
            for i in range(n):
                x = c.AND(sel[i][p], keys[i][r])
                acc = x if acc is None else c.XOR(acc, x)
            new[p][r] = acc
    return new, (g1 - g0, c.size - g1)


def build_radix(n, w, order):
    c = Circ(n * w); keys = keys_of(c, n, w); cnt = rt = 0; eq = None
    for s in range(w):
        t = w - 1 - s if order == 'lsd' else s
        route = list(range(w)) if order == 'lsd' else list(range(t, w))
        keys, (a, b_) = partition_pass(c, keys, t, eq, route)
        cnt += a; rt += b_
        if order == 'msb' and t < w - 1:
            e = [c.XNOR(keys[p][t], keys[p + 1][t]) for p in range(n - 1)]
            eq = e if eq is None else [c.AND(eq[p], e[p]) for p in range(n - 1)]
    return finish(c, keys), {'raw_counting': cnt, 'raw_routing': rt}


def est_radix(n, w, order):
    r = w * (w + 1) // 2 if order == 'msb' else w * w
    return r * (2 * n * n) + w * 5 * n * n


# ---------------------------------------------------------------- (d) counting sort over key values
def ge_indicators(c, bits):
    """bits MSB first; returns G[v] = [value >= v], v = 1..2^m-1 (index v-1)"""
    if len(bits) == 1: return [bits[0]]
    low = ge_indicators(c, bits[1:]); top = bits[0]; h = 1 << (len(bits) - 1)
    return [c.OR(top, low[v - 1]) for v in range(1, h)] + [top] + [c.AND(top, low[u - 1]) for u in range(1, h)]


def build_bucket(n, w):
    c = Circ(n * w); V = 1 << w
    G = [ge_indicators(c, [i * w + j for j in range(w)]) for i in range(n)]
    s = {}                                   # s[v][p] = [out_p >= v]
    for v in range(1, V):
        T = P.thermo_best(c, [G[i][v - 1] for i in range(n)])
        s[v] = [T[n - 1 - p] for p in range(n)]
    outs = []
    for p in range(n):
        for j in range(w):
            t = w - 1 - j; acc = None
            for m in range(1, V >> t):
                x = s[m << t][p]
                acc = x if acc is None else c.XOR(acc, x)
            outs.append(acc)
    c.outputs = outs
    return c, {}


def est_bucket(n, w): return (1 << w) * (9 * n + 3 * n)


# ---------------------------------------------------------------- (e) rank and route
def le_wires(c, A, B):
    """[A <= B], MSB-first bit lists, 4w-3 gates"""
    r = c.LE(A[-1], B[-1])
    for j in range(len(A) - 2, -1, -1):
        e = c.XNOR(A[j], B[j]); t = c.XOR(r, B[j]); r = c.XOR(B[j], c.AND(e, t))
    return r


def build_rank(n, w):
    c = Circ(n * w); K = keys_of(c, n, w)
    contrib = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            x = le_wires(c, K[i], K[j])          # i<=j : i before j
            contrib[j].append(x); contrib[i].append(c.NOT(x))
    g0 = c.size
    sel = []
    for x in range(n):
        T = P.thermo_best(c, contrib[x])         # T[m-1] = [rank >= m], m = 1..n-1
        one = c.CONST(1); zero = c.CONST(0)
        Tm = [one] + T + [zero]
        sel.append([c.ANDN(Tm[p], Tm[p + 1]) for p in range(n)])
    g1 = c.size
    outs = []
    for p in range(n):
        for j in range(w):
            acc = None
            for x in range(n):
                y = c.AND(sel[x][p], K[x][j]); acc = y if acc is None else c.XOR(acc, y)
            outs.append(acc)
    c.outputs = outs
    return c, {'raw_compare': g0, 'raw_rank_decode': g1 - g0, 'raw_routing': c.size - g1}


def est_rank(n, w): return n * (n - 1) // 2 * (4 * w - 3) + 8 * n * n + 2 * n * n * w


TRICKS = {
    'net': (lambda n, w: build_net(n, w), lambda n, w: 0),
    'count1': (build_count1, lambda n, w: 0),
    'radix_lsd': (lambda n, w: build_radix(n, w, 'lsd'), lambda n, w: est_radix(n, w, 'lsd')),
    'radix_msb': (lambda n, w: build_radix(n, w, 'msb'), lambda n, w: est_radix(n, w, 'msb')),
    'bucket': (build_bucket, est_bucket),
    'rank_route': (build_rank, est_rank),
}


def run(out='tricks.json', only=None):
    here = os.path.dirname(os.path.abspath(__file__)); path = os.path.join(here, out)
    res = json.load(open(path)) if os.path.exists(path) else {}
    for name, (build, est) in TRICKS.items():
        if only and name not in only: continue
        for w in WS:
            if name == 'count1' and w != 1: continue
            for n in NS:
                key = f'{name}/{n}/{w}'
                if key in res: continue
                if est(n, w) > 1.3 * CAP:
                    res[key] = {'skipped': 'estimate %d' % est(n, w)}; continue
                t0 = time.time()
                c, extra = build(n, w)
                raw = c.size
                if raw > 2 * CAP:
                    res[key] = {'skipped': 'raw %d' % raw}; continue
                s = simplify(c)
                mode = verify(s, 'sort', n, w)
                res[key] = dict(n=n, w=w, raw=raw, size=s.size, verified=mode, secs=round(time.time() - t0, 1), **extra)
                print(key, res[key], flush=True)
                json.dump(res, open(path, 'w'), indent=0)
    return res


if __name__ == '__main__':
    run(only=sys.argv[1:] or None)
