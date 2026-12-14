"""ROUTE(n,t,p): min B2 gates routing n records (t-bit tag, p-bit payload) into increasing-tag
order, on inputs with pairwise distinct tags (all other inputs are don't-cares).

Layout: input index i*(t+p)+j; j<t tag bits MSB first, then payload bits (bit p of a row
integer = input p).  Variants: 'pay' (outputs = payload bits of sorted records) and
'full' (tag bits too).  Usage: python route.py n t p variant [cap_seconds]  -> appends JSON to
route_results.jsonl.  Upper bound U: sorting-network of conditional swaps (c = 4 gates per
swapped bit pair: d=a^b, e=d&s, a^e, b^e), shared and pruned; then SAT downward from U-1 and
SAT/UNSAT upward from 0 (cap per call).
"""
import itertools, json, sys, time
import inspect, multiprocessing as mp
import exact
from exact import check_synth

# exact._synth can pick one gate for two outputs whose targets are complements (the assert in it
# then fails).  Patched copy: forbid sharing a gate between outputs of different complement class.
_src = inspect.getsource(exact._synth).replace(
    "    def xl(i, r, val):",
    "    for h1 in range(len(Tn)):\n        for h2 in range(h1 + 1, len(Tn)):\n"
    "            if comp[h1] != comp[h2]:\n                for i in range(W):\n"
    "                    if (h1, i) in G and (h2, i) in G:\n                        cl.append([-G[h1, i], -G[h2, i]])\n"
    "    def xl(i, r, val):", 1)
assert "comp[h1] != comp[h2]" in _src
exec(_src, exact.__dict__)
_synth = exact.__dict__['_synth']


def _worker(q, args):
    try:
        q.put(_synth(*args))
    except Exception as e:  # report crashes instead of masquerading as a timeout
        q.put(('ERROR', repr(e)))


EST_MAX = 1.2e7


def synth(N, rows, T, s, timeout):
    ctx = mp.get_context('fork'); q = ctx.Queue()
    W = N + s
    est = sum(i * (i - 1) // 2 for i in range(N, W)) * (len(rows) - 1) * 7   # ~ clause count
    if est > EST_MAX:
        return ('SKIPPED_MEM', est)
    pr = ctx.Process(target=_worker, args=(q, (N, rows, T, s, 'cadical153', True))); pr.start()
    import queue, time as _t
    t0 = _t.time(); res = ('TIMEOUT',)
    while _t.time() - t0 < timeout:
        try:
            res = q.get(timeout=1); break
        except queue.Empty:
            if not pr.is_alive():
                try: res = q.get(timeout=1)
                except queue.Empty: res = ('MEMOUT_OR_CRASH',)
                break
    pr.terminate(); pr.join()
    return res

NET = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]}


def rows_targets(n, t, p, variant):
    w = t + p
    rows, T = [], None
    outs = [(i, j) for i in range(n) for j in range(w) if variant == 'full' or j >= t]
    T = [[] for _ in outs]
    for tags in itertools.permutations(range(2 ** t), n):
        order = sorted(range(n), key=lambda i: tags[i])
        for pay in itertools.product(range(2 ** p), repeat=n):
            x = 0
            rec = []
            for i in range(n):
                bits = [(tags[i] >> (t - 1 - j)) & 1 for j in range(t)] + \
                       [(pay[i] >> (p - 1 - j)) & 1 for j in range(p)]
                rec.append(bits)
                for j in range(w):
                    x |= bits[j] << (i * w + j)
            rows.append(x)
            for h, (i, j) in enumerate(outs):
                T[h].append(rec[order[i]][j])
    return rows, T, outs


class B:
    def __init__(s, N):
        s.N = N; s.gates = []; s.memo = {}

    def g(s, a, b, tt):  # tt = (f00,f01,f10,f11)
        if a == b:
            raise ValueError
        key = (a, b, tt)
        if key not in s.memo:
            s.gates.append([a, b, list(tt)]); s.memo[key] = s.N + len(s.gates) - 1
        return s.memo[key]
    def xor(s, a, b): return s.g(a, b, (0, 1, 1, 0))
    def and_(s, a, b): return s.g(a, b, (0, 0, 0, 1))
    def andn(s, a, b): return s.g(a, b, (0, 0, 1, 0))  # a & ~b


def prune(N, gates, outs):
    live = set(outs)
    for gi in range(len(gates) - 1, -1, -1):
        if N + gi in live:
            live.add(gates[gi][0]); live.add(gates[gi][1])
    idx = {}; ng = []
    for gi, (a, b, tt) in enumerate(gates):
        if N + gi in live:
            idx[N + gi] = N + len(ng); ng.append([idx.get(a, a), idx.get(b, b), tt])
    return ng, [idx.get(o, o) for o in outs]


def upper(n, t, p, variant):
    w = t + p; N = n * w; b = B(N)
    rec = [[i * w + j for j in range(w)] for i in range(n)]
    for lo, hi in NET[n]:
        A, Bn = rec[lo], rec[hi]
        # s = [tag A > tag B]; tags distinct so at the last bit s = a_last if all above equal
        g = A[t - 1]
        for j in range(t - 2, -1, -1):
            m = b.xor(A[j], Bn[j])
            g = b.xor(g, b.and_(m, b.xor(A[j], g)))   # m ? a_j : g
        s = g
        for j in range(w):
            d = b.xor(A[j], Bn[j]); e = b.and_(d, s)
            A[j], Bn[j] = b.xor(A[j], e), b.xor(Bn[j], e)
    outs = [rec[i][j] for i in range(n) for j in range(w) if variant == 'full' or j >= t]
    if variant == 'full' and n in (2, 4):
        # on distinct tags with n = 2^t the output tags are the constants 0..n-1: one constant gate
        # per distinct constant value instead of carrying tags through the network
        c = {0: b.g(0, 1, (0, 0, 0, 0)), 1: b.g(0, 1, (1, 1, 1, 1))}
        if n == 2 or t == 2:
            outs = [c[(i >> (t - 1 - j)) & 1] if j < t else rec[i][j] for i in range(n) for j in range(w)]
    return prune(N, b.gates, outs)


def run(n, t, p, variant, cap):
    w = t + p; N = n * w
    rows, T, outs = rows_targets(n, t, p, variant)
    gates, o = upper(n, t, p, variant)
    check_synth(N, rows, T, gates, o)
    U = len(gates)
    rec = dict(n=n, t=t, p=p, variant=variant, N=N, rows=len(rows), U=U, down=[], up=[])
    log = lambda: open('route_results.jsonl', 'a').write(json.dumps(rec) + '\n')
    best = U
    s = U - 1
    while s >= 1:                       # downward
        t0 = time.time(); r = synth(N, rows, T, s, cap)
        rec['down'].append([s, r[0], round(time.time() - t0, 1)])
        if r[0] != 'SAT':
            break
        check_synth(N, rows, T, r[1], r[2]); best = s; s -= 1
    L = 0
    s = 1                               # upward: L = smallest s not yet refuted
    while s < best:
        t0 = time.time(); r = synth(N, rows, T, s, cap)
        rec['up'].append([s, r[0], round(time.time() - t0, 1)])
        if r[0] == 'UNSAT':
            s += 1; L = s
        elif r[0] == 'SAT':
            check_synth(N, rows, T, r[1], r[2]); best = s; break
        else:
            break
    rec['best'] = best; rec['L'] = max(L, 0) if L else 1
    rec['exact'] = (rec['L'] == best)
    log(); print(rec)


if __name__ == '__main__':
    n, t, p = map(int, sys.argv[1:4]); run(n, t, p, sys.argv[4], float(sys.argv[5]) if len(sys.argv) > 5 else 120)
