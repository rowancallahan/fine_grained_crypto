import json, sys, itertools, random, glob
from killeval import tables, classes, restrict
AND, OR, XOR, ANDN = [0,0,0,1], [0,1,1,1], [0,1,1,0], [0,1,0,0]
def bit(f, a): return f >> a & 1
def subst(n, f, hf, i, j, e):
    R = 1 << n; r = 0; m = ~((1 << i) | (1 << j))
    for a in range(R):
        v = bit(hf, a) ^ e
        r |= bit(f, (a & m) | (v << i) | ((1 - v) << j)) << a
    return r
def analyse(n, gates):
    t = tables(n, gates); wires = t; gt = t[n:]; N = len(classes(n, gt))
    R = 1 << n; M = (1 << R) - 1
    # thresholds check
    thr = {(sum(1 << a for a in range(R) if bin(a).count('1') >= k)) for k in range(1, n + 1)}
    nz = lambda f: f ^ M if f & 1 else f
    have = {nz(f) for f in t}; assert all(nz(x) in have for x in thr), 'not threshold-computing'
    best = (-1, None)
    for i, j in itertools.combinations(range(n), 2):
        dep = lambda f: any((f >> a & 1) != (f >> (a ^ (1 << v)) & 1) for v in (i, j) for a in range(R))
        for w, hf in enumerate(wires):
            if dep(hf): continue
            for e in (0, 1):
                S2 = len(classes(n, [subst(n, f, hf, i, j, e) for f in gt]))
                k = N - S2
                if k > best[0]: best = (k, (i, j, w, e))
    b2 = -1
    for i, j in itertools.combinations(range(n), 2):
        for c in (0, 1):
            for d in (0, 1):
                S2 = len(classes(n, [restrict(n, restrict(n, f, i, c), j, d) for f in gt])); b2 = max(b2, N - S2)
    return N, best, b2
def cmp_net(n, net, modes=None, rnd=None):
    gates = []; v = list(range(n))
    def g(a, b, tt): gates.append([a, b, tt]); return n + len(gates) - 1
    for i, j in net:
        a, b = v[i], v[j]; mode = rnd.randrange(4) if rnd else 0
        if mode == 0: lo = g(a, b, AND); hi = g(a, b, OR)
        elif mode == 1: lo = g(a, b, AND); x = g(a, b, XOR); hi = g(x, lo, XOR)
        elif mode == 2: hi = g(a, b, OR); x = g(a, b, XOR); lo = g(x, hi, XOR)
        else: lo = g(a, b, AND); d = g(b, lo, XOR); hi = g(a, d, OR)
        v[i], v[j] = lo, hi
    return gates
def sorts(n, net):
    for x in itertools.product((0,1), repeat=n):
        v = list(x)
        for i, j in net:
            if v[i] > v[j]: v[i], v[j] = v[j], v[i]
        if v != sorted(v): return False
    return True
def rand_net(n, rnd):
    net = []
    while not sorts(n, net): net.append(tuple(sorted(rnd.sample(range(n), 2))))
    k = 0
    while k < len(net):
        t = net[:k] + net[k+1:]
        if sorts(n, t): net = t
        else: k += 1
    return net
def adder_sorter(n, style, rnd=None):
    """popcount by full adders (carry-save tree), then decode thresholds. style: 0 plain, 1 xor-heavy (masked), 2 random mixture"""
    gates = []
    def g(a, b, tt): gates.append([a, b, tt]); return n + len(gates) - 1
    def FA(a, b, c):
        st = style if style < 2 else rnd.randrange(2)
        if st == 0:
            x = g(a, b, XOR); s = g(x, c, XOR); p = g(a, b, AND); q = g(x, c, AND); co = g(p, q, OR)
        else:
            x = g(a, b, XOR); s = g(x, c, XOR); y = g(a, c, XOR); z = g(x, y, AND); co = g(a, z, XOR)  # maj = a ^ ((a^b)&(a^c))
        return s, co
    def HA(a, b): return g(a, b, XOR), g(a, b, AND)
    cols = {0: list(range(n))}; w = 0
    out = []
    while w in cols or any(k >= w for k in cols):
        c = cols.get(w, [])
        if not c: 
            if not any(k > w for k in cols): break
            out.append(None); w += 1; continue
        while len(c) > 1:
            if len(c) >= 3: s, co = FA(c.pop(), c.pop(), c.pop())
            else: s, co = HA(c.pop(), c.pop())
            c.append(s); cols.setdefault(w + 1, []).append(co)
        out.append(c[0]); w += 1
    # decode thresholds from count bits via generic: T_k = OR over counts >= k ; build with simple recursion on bits msb-first
    bits = out; B = len(bits)
    def thr(k):  # count >= k, msb-first: ge(b, k) 
        def ge(b, k):  # considering bits b..0 : (count mod 2^(b+1)) >= k
            if k <= 0: return None  # true
            if k > (1 << (b + 1)) - 1: return False
            half = 1 << b
            if k <= half:  # bit b set -> true; else need lower
                lo = ge(b - 1, k) if b > 0 else False
                if lo is None: return None
                if lo is False: return bits[b]
                return g(bits[b], lo, OR)
            else:
                lo = ge(b - 1, k - half)
                if lo is None: return bits[b]
                if lo is False: return False
                return g(bits[b], lo, AND)
        return ge(B - 1, k)
    for k in range(1, n + 1): thr(k)
    return gates
if __name__ == '__main__':
    rows = []
    def run(name, n, gates):
        N, (k, arg), b2 = analyse(n, gates); rows.append((name, n, len(gates), N, k, arg, b2))
        print(f'{name}\tn={n}\tsize={len(gates)}\tN={N}\tpairKill={k}\t(i,j,h,e)={arg}\ttwostep={b2}', flush=True)
    which = sys.argv[1]
    if which == '4':
        run('sort41', 4, cmp_net(4, [(0,2),(1,3),(0,1),(2,3),(1,2)]))
        for fn in sorted(glob.glob('pair_sat_4_*.jsonl')):
            L = [json.loads(l) for l in open(fn)]
            res = []
            for gs in L: res.append(analyse(4, gs))
            ks = [r[1][0] for r in res]; mn = min(range(len(L)), key=lambda x: ks[x])
            from collections import Counter
            print(fn, 'count', len(L), 'pairKill hist', sorted(Counter(ks).items()), 'twostep hist', sorted(Counter(r[2] for r in res).items()), 'N range', min(r[0] for r in res), max(r[0] for r in res))
            print('  minimiser', L[mn], res[mn])
        rnd = random.Random(1); ks = []; best = None
        for _ in range(200):
            net = rand_net(4, rnd); gs = cmp_net(4, net, rnd=rnd); r = analyse(4, gs); ks.append(r[1][0])
            if best is None or r[1][0] < best[0]: best = (r[1][0], net, r)
        from collections import Counter
        print('random4 hist', sorted(Counter(ks).items()), 'min', best)
        for st in (0, 1): run(f'adder4 style{st}', 4, adder_sorter(4, st))
    if which == '5':
        for l in open('../search/constructed.jsonl'):
            d = json.loads(l); c = d['circuit']
            if c['kind'] == 'sort' and c['n'] == 5 and c['w'] == 1: run('constructed ' + d['note'][:30], 5, c['gates'])
        rnd = random.Random(2); from collections import Counter; ks = []; best = None
        for _ in range(60):
            net = rand_net(5, rnd); gs = cmp_net(5, net, rnd=rnd); r = analyse(5, gs); ks.append(r[1][0])
            if best is None or r[1][0] < best[0]: best = (r[1][0], net, r)
        print('random5 hist', sorted(Counter(ks).items()), 'min', best)
        run('9cmp plain', 5, cmp_net(5, [(0,1),(3,4),(2,4),(2,3),(1,4),(0,3),(0,2),(1,3),(1,2)]))
        for st in (0, 1): run(f'adder5 style{st}', 5, adder_sorter(5, st))
        for s in range(4): run(f'adder5 mixed{s}', 5, adder_sorter(5, 2, random.Random(s)))
    if which == '6':
        net = [(0,5),(1,3),(2,4),(1,2),(3,4),(0,3),(2,5),(0,1),(2,3),(4,5),(1,2),(3,4)]
        assert sorts(6, net)
        run('12cmp plain', 6, cmp_net(6, net))
        run('12cmp mixed', 6, cmp_net(6, net, rnd=random.Random(5)))
        for st in (0, 1): run(f'adder6 style{st}', 6, adder_sorter(6, st))
