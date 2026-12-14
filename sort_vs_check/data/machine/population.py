"""Population of correct sorters for a cell (n,w): build, dedupe, analyse (class counts, losses
under restrictions) and extract the functions common to all of them.  See results_population.md.

Convention (as data/blockzero/sorter.py, Fam): a *class* is {f, ~f} of a gate's truth table over all
2^(nw) inputs, normalised so that row 0 has value 0.  Non-trivial = not constant and not an input
literal (+-x_p).  N(S) = number of distinct non-trivial classes among all gate wires.
Loss under a restriction rho = N(S) - N(S|rho), where N(S|rho) = number of distinct non-trivial
classes of the gate functions restricted to the subcube/subspace rho (trivial = constants and the
restricted input literals).  This equals the class count of the re-simplified restricted circuit
(simplify merges equal/complementary functions), without re-synthesis.
Usage: python population.py [cell ...]   e.g.  python population.py 2,2 3,3
"""
import sys, os, json, random, itertools
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from circ import Circ, simplify, verify, tables, full_inputs
import programs as P
from programs import Machine, NETWORKS, check_network

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'population')

# ------------------------------------------------------------------ comparators
def cmpx_msb(M, i, k, variant=1):
    """MSB-first (eq, gt) scan, then conditional swap"""
    c, w = M.c, M.w
    A = [M.tape[M.cell(i, j)] for j in range(w)]
    B = [M.tape[M.cell(k, j)] for j in range(w)]
    if variant == 1:
        eq = c.XNOR(A[0], B[0]); gt = c.ANDN(A[0], B[0])
        for j in range(1, w):
            t = c.ANDN(A[j], B[j])
            gt = c.OR(gt, c.AND(eq, t))
            if j < w - 1: eq = c.AND(eq, c.XNOR(A[j], B[j]))
        le = c.NOT(gt)
        M.swap_if(i, k, le)
    else:
        d = [c.XOR(A[j], B[j]) for j in range(w)]
        gt = c.ANDN(A[0], B[0]); eq = c.NOT(d[0]) if w > 1 else None
        for j in range(1, w):
            t = c.AND(eq, d[j])
            gt = c.OR(gt, c.AND(t, A[j]))
            if j < w - 1: eq = c.ANDN(eq, d[j])
        M.tape[M.cell(i, 0)] = c.AND(A[0], B[0]) if w == 1 else c.AND(A[0], B[0])
        # min/max: top bit min = AND is only right when no swap needed beyond; use swap form for all bits
        for j in range(w):
            u = c.AND(d[j], gt)
            M.tape[M.cell(i, j)] = c.XOR(A[j], u)
            M.tape[M.cell(k, j)] = c.XOR(B[j], u)

def le_wire(M, i, k, how):
    """[key_i <= key_k] by several scan styles"""
    c, w = M.c, M.w
    A = [M.tape[M.cell(i, j)] for j in range(w)]
    B = [M.tape[M.cell(k, j)] for j in range(w)]
    if how == 'lsbmux': return M.compare(i, k)
    if how == 'lsbborrow':        # r = (a<b) | (a==b & r), LSB first
        r = c.LE(A[w - 1], B[w - 1])
        for j in range(w - 2, -1, -1):
            r = c.OR(c.ANDN(B[j], A[j]), c.AND(c.XNOR(A[j], B[j]), r))
        return r
    if how == 'msbeq':
        gt = c.ANDN(A[0], B[0]); eq = c.XNOR(A[0], B[0])
        for j in range(1, w):
            gt = c.OR(gt, c.AND(eq, c.ANDN(A[j], B[j])))
            if j < w - 1: eq = c.AND(eq, c.XNOR(A[j], B[j]))
        return c.NOT(gt)
    if how == 'msbd':
        d = [c.XOR(A[j], B[j]) for j in range(w)]
        gt = c.AND(d[0], A[0]); eq = c.NOT(d[0])
        for j in range(1, w):
            gt = c.OR(gt, c.AND(c.AND(eq, d[j]), A[j]))
            if j < w - 1: eq = c.ANDN(eq, d[j])
        return c.NOT(gt)
    raise ValueError(how)

def swap_mux(M, i, k, le):
    c = M.c
    for j in range(M.w):
        pa, pb = M.cell(i, j), M.cell(k, j)
        a, b = M.tape[pa], M.tape[pb]
        lo = c.OR(c.AND(le, a), c.ANDN(b, le))      # min
        hi = c.OR(c.AND(le, b), c.ANDN(a, le))      # max
        M.tape[pa], M.tape[pb] = lo, hi

def comparator_fn(name, w):
    if '+' in name:
        how, sw = name.split('+')
        def f(M, a, b):
            le = le_wire(M, a, b, how)
            (M.swap_if(a, b, le) if sw == 'xor' else swap_mux(M, a, b, le))
        return f
    if w == 1 or name == 'generic': return lambda M, a, b: M.cmpx(a, b)
    if name == 'shared': return P.cmpx_shared
    if name == 'box': return P.cmpx_box22
    if name == 'msb1': return lambda M, a, b: cmpx_msb(M, a, b, 1)
    if name == 'msb2': return lambda M, a, b: cmpx_msb(M, a, b, 2)
    raise ValueError(name)

def comparators_for(w):
    return ['generic'] if w == 1 else (['generic', 'shared', 'msb1', 'msb2'] + [h + '+' + sw for h in ('lsbmux', 'lsbborrow', 'msbeq', 'msbd') for sw in ('xor', 'mux')] + (['box'] if w == 2 else []))

def build_net(n, w, net, comps, order=None):
    """comps: comparator name, or list of names (one per comparator)"""
    M = Machine(n, w)
    for t, (a, b) in enumerate(net):
        nm = comps if isinstance(comps, str) else comps[t]
        comparator_fn(nm, w)(M, a, b)
    c = M.c
    c.outputs = [M.tape[M.cell(p, j)] for p in (order or range(n)) for j in range(w)]
    return c

def check_net_order(net, n, order):
    for x in range(1 << n):
        v = [(x >> i) & 1 for i in range(n)]
        for a, b in net:
            if v[a] > v[b]: v[a], v[b] = v[b], v[a]
        s = [v[p] for p in order]
        if any(s[i] > s[i + 1] for i in range(n - 1)): return False
    return True

# ------------------------------------------------------------------ networks
def oe_merge(a, b, net):
    """Batcher odd-even merge of sorted position lists a, b (any lengths); returns sorted list"""
    if not a: return list(b)
    if not b: return list(a)
    if len(a) == 1 and len(b) == 1:
        net.append((a[0], b[0])); return [a[0], b[0]]
    ev = oe_merge(a[0::2], b[0::2], net)
    od = oe_merge(a[1::2], b[1::2], net)
    res = [ev[0]]
    # interleave: ev[1],od[0],ev[2],od[1],... with comparators (od[i], ev[i+1])
    i = 0
    while i < len(od) or i + 1 < len(ev):
        if i < len(od) and i + 1 < len(ev):
            net.append((od[i], ev[i + 1])); res += [od[i], ev[i + 1]]
        elif i < len(od): res.append(od[i])
        else: res.append(ev[i + 1])
        i += 1
    return res

def ins_merge(a, b, net):
    """insert elements of b one by one into sorted a (linear insertion)"""
    cur = list(a)
    for x in b:
        cur.append(x)
        for m in range(len(cur) - 1, 0, -1): net.append((cur[m - 1], cur[m])); cur[m - 1], cur[m] = cur[m - 1], cur[m]
    return cur

def merge_sort(pos, net, merge, split='half'):
    if len(pos) <= 1: return list(pos)
    h = len(pos) // 2 if split == 'half' else 1
    return merge(merge_sort(pos[:h], net, merge, split), merge_sort(pos[h:], net, merge, split), net)

def random_network(n, rng, adjacent=False):
    while True:
        net = []
        while True:
            a, b = sorted(rng.sample(range(n), 2))
            if adjacent: b = a + 1 if a + 1 < n else a; a = b - 1
            net.append((a, b))
            if len(net) >= n - 1 and check_network(net, n): break
            if len(net) > 6 * n * n: break
        if check_network(net, n): break
    # prune
    ch = True
    while ch:
        ch = False
        for t in range(len(net)):
            tr = net[:t] + net[t + 1:]
            if check_network(tr, n): net = tr; ch = True; break
    return net

# ------------------------------------------------------------------ rank sorter
def rank_sorter(n, w):
    """compute ge_ik=[key_i<=key_k] (i<k, LSB-first ripple), one-hot ranks by incremental DP, mux outputs"""
    M = Machine(n, w); c = M.c
    ge = {}
    for i in range(n):
        for k in range(i + 1, n):
            ge[i, k] = c.LE(M.tape[i], M.tape[k]) if w == 1 else M.compare(i, k)
    sel = []
    for i in range(n):
        ind = []   # indicators "key k beats key i" i.e. counts toward rank_i
        for k in range(n):
            if k == i: continue
            ind.append(c.NOT(ge[i, k]) if k > i else ge[k, i])
        cur = [None]  # one-hot, None = constant... start with [True]
        cur = ['T']
        for b in ind:
            new = []
            for m in range(len(cur) + 1):
                lo = cur[m] if m < len(cur) else None            # count stays m (indicator 0)
                hi = cur[m - 1] if m >= 1 else None              # count was m-1 and indicator 1
                t0 = None if lo is None else (c.NOT(b) if lo == 'T' else c.ANDN(lo, b))
                t1 = None if hi is None else (b if hi == 'T' else c.AND(hi, b))
                new.append(t1 if t0 is None else t0 if t1 is None else c.OR(t0, t1))
            cur = new
        sel.append(cur)
    outs = []
    for m in range(n):
        for j in range(w):
            acc = None
            for i in range(n):
                t = c.AND(sel[i][m], M.tape[M.cell(i, j)])
                acc = t if acc is None else c.OR(acc, t)
            outs.append(acc)
    c.outputs = outs
    return c

# ------------------------------------------------------------------ analysis helpers
def class_set(c):
    v, mask = tables(c)
    N = c.N
    triv = {0} | {norm(v[p], mask) for p in range(N)}
    return {norm(t, mask) for t in v[N:]} - triv

def norm(t, mask): return t ^ mask if t & 1 else t

def to_bits(t, R):
    return np.unpackbits(np.frombuffer(t.to_bytes(R // 8 if R >= 8 else 1, 'little'), np.uint8), bitorder='little')[:R]

def restrictions(n, w):
    """list of (kind, label, row-index selector fn(rowindices)->bool mask) ; row index = input integer (bit p = x_p)"""
    N = n * w; R = 1 << N
    A = np.arange(R)
    bit = lambda p: (A >> p) & 1
    out = []
    for i in range(n):
        for cv in (0, 1):
            sel = np.ones(R, bool)
            for j in range(w): sel &= bit(i * w + j) == cv
            out.append(('a_key', 'key%d:=%s' % (i, str(cv) * w), sel))
    for j in range(w):
        for cv in (0, 1):
            sel = np.ones(R, bool)
            for i in range(n): sel &= bit(i * w + j) == cv
            out.append(('b_layer', 'bit%d(all keys):=%d' % (j, cv), sel))
    for p in range(N):
        for cv in (0, 1):
            out.append(('c_input', 'x%d(key%d,bit%d):=%d' % (p, p // w, p % w, cv), bit(p) == cv))
    for p in range(N):
        for q in range(N):
            if p != q:
                for cv in (0, 1):
                    out.append(('d_affine', 'x%d:=x%d^%d' % (p, q, cv), (bit(p) ^ bit(q)) == cv))
    return out

def analyse(c, n, w, RS):
    N = n * w; R = 1 << N
    v, mask = tables(c)
    triv = {0} | {norm(v[p], mask) for p in range(N)}
    cls = sorted({norm(t, mask) for t in v[N:]} - triv)
    Ac = np.array([to_bits(t, R) for t in cls], np.uint8).reshape(len(cls), R)
    Al = np.array([to_bits(v[p], R) for p in range(N)] + [np.zeros(R, np.uint8)], np.uint8)
    res = {'classes': len(cls)}
    losses = {}
    for kind, lab, sel in RS:
        idx = np.nonzero(sel)[0]
        def keys(A):
            B = A[:, idx]
            B = B ^ B[:, :1]
            return {bytes(np.packbits(r)) for r in B}
        after = len(keys(Ac) - keys(Al))
        losses[lab] = (kind, len(cls) - after)
    res['losses'] = losses
    return res

# ------------------------------------------------------------------ population
def build_population(n, w, seed=1, nrand=120):
    rng = random.Random(seed)
    nets = {}   # (net tuple, order tuple) -> name
    for nm, f in NETWORKS.items():
        nets[(tuple(f(n)), tuple(range(n)))] = nm
    for nm, mg in (('mergesort-oddeven', oe_merge), ('mergesort-insertion', ins_merge)):
        for sp in ('half', 'one'):
            net = []; order = merge_sort(list(range(n)), net, mg, sp)
            nets.setdefault((tuple(net), tuple(order)), nm + '-' + sp)
    net = P.net_bitonic_like_merge(n); nets.setdefault((tuple(net), tuple(range(n))), 'recmerge-insertion')
    for t in range(nrand):
        net = random_network(n, rng, adjacent=(t % 3 == 0))
        nets.setdefault((tuple(net), tuple(range(n))), 'random%d' % t)
    cands = []   # (name, circ)
    comps = comparators_for(w)
    for (net, order), nm in nets.items():
        if not check_net_order(net, n, order): continue
        for cp in comps:
            cands.append(('%s/%s' % (nm, cp), build_net(n, w, net, cp, order)))
        if w > 1:
            for r in range(3):    # mixed comparators
                cl = [rng.choice(comps) for _ in net]
                cands.append(('%s/mixed%d' % (nm, r), build_net(n, w, net, cl, order)))
    if n <= 5:
        cands.append(('ranksort', rank_sorter(n, w)))
    if w == 1:
        cands.append(('fa-recursion', P.sorter_1bit_fa(n)))
        cands.append(('counting', P.sorter_1bit_counting(n)))
    seen = {}      # function-set key -> index
    spec_keys = set()
    pop = []
    stats = {'built': len(cands)}
    for nm, c in cands:
        c = simplify(c)
        verify(c, 'sort', n, w)
        spec_keys.add((c.size, tuple(sorted(tuple(g[2]) for g in c.gates))))
        cs = frozenset(class_set(c))
        if cs in seen: seen[cs][2].append(nm); continue
        ent = [nm, c, [nm], cs]; seen[cs] = ent; pop.append(ent)
    stats['distinct_function_sets'] = len(pop)
    stats['distinct_spec_key'] = len(spec_keys)
    return pop, stats

# ------------------------------------------------------------------ naming of functions
def make_library(n, w):
    N = n * w; R = 1 << N
    words, mask = full_inputs(N)
    from circ import target_tables
    lib = {}
    def add(name, t):                  # first name wins
        lib.setdefault(norm(t, mask), name)
    xn = lambda i, j: 'x%d.%d' % (i, j)
    for h, t in enumerate(target_tables('sort', n, w)):
        add('OUT[sorted key %d bit %d]' % (h // w, h % w), t)
    for j in range(w):
        for th in range(1, n + 1):
            t = 0
            for x in range(R):
                if sum((x >> (i * w + j)) & 1 for i in range(n)) >= th: t |= 1 << x
            add('layer%d: >=%d of %d bits' % (j, th, n), t)
    for r in range(2, N + 1):
        for S in itertools.combinations(range(N), r):
            t = 0
            for p in S: t ^= words[p]
            add('XOR(' + ','.join(xn(p // w, p % w) for p in S) + ')', t)
    for r in range(2, min(N, 4) + 1):
        for S in itertools.combinations(range(N), r):
            for pol in itertools.product((0, 1), repeat=r):
                t = mask
                for p, pl in zip(S, pol): t &= words[p] ^ (mask if pl else 0)
                add('AND/OR(' + ','.join(('~' if pl else '') + xn(p // w, p % w) for p, pl in zip(S, pol)) + ')', t)
    for i in range(n):
        for k in range(n):
            if i == k: continue
            for tpre in range(1, w + 1):
                le = eq = lt = 0
                for x in range(R):
                    a = [(x >> (i * w + j)) & 1 for j in range(tpre)]
                    b = [(x >> (k * w + j)) & 1 for j in range(tpre)]
                    if a <= b: le |= 1 << x
                    if a < b: lt |= 1 << x
                    if a == b: eq |= 1 << x
                sf = 'top %d bit%s' % (tpre, 's' if tpre > 1 else '')
                add('[key%d<=key%d on %s]' % (i, k, sf), le)
                add('[key%d<key%d on %s]' % (i, k, sf), lt)
                if i < k: add('[key%d==key%d on %s]' % (i, k, sf), eq)
    # bit j of the m-th smallest (0-based) of a sub-collection of keys: internals of sub-sorters
    for r in range(2, n + 1):
        for S in itertools.combinations(range(n), r):
            tabs = [[0] * w for _ in range(r)]
            for x in range(R):
                ks = sorted(tuple((x >> (i * w + j)) & 1 for j in range(w)) for i in S)
                for m in range(r):
                    for j in range(w):
                        if ks[m][j]: tabs[m][j] |= 1 << x
            for m in range(r):
                for j in range(w):
                    add('bit%d of %s of keys{%s}' % (j, ['min', '2nd-smallest', '3rd-smallest', '4th-smallest', '5th-smallest'][m] if m < r - 1 else 'max', ','.join(map(str, S))), tabs[m][j])
    # symmetric functions of one bit layer (weight sets)
    for j in range(w):
        wt = [bin(x).count('1') for x in range(1 << n)]
        for ws in range(1, (1 << (n + 1)) - 1):
            W = {q for q in range(n + 1) if (ws >> q) & 1}
            t = 0
            for x in range(R):
                if sum((x >> (i * w + j)) & 1 for i in range(n)) in W: t |= 1 << x
            add('layer%d symmetric: weight in %s' % (j, sorted(W)), t)
    return lib

def describe(t, lib, N, w):
    k = t
    if k in lib: return lib[k]
    R = 1 << N
    b = to_bits(t, R)
    sup = [p for p in range(N) if (b.reshape([2] * N)[(slice(None),) * (N - 1 - p) + (0,)] != b.reshape([2] * N)[(slice(None),) * (N - 1 - p) + (1,)]).any()]
    return 'other(support=%s, ones=%d/%d)' % (','.join('%d.%d' % (p // w, p % w) for p in sup), int(b.sum()), R)

# ------------------------------------------------------------------ main
def run_cell(n, w, nrand=120):
    os.makedirs(OUT, exist_ok=True)
    pop, stats = build_population(n, w, nrand=nrand)
    RS = restrictions(n, w)
    N = n * w
    rows = []
    with open(os.path.join(OUT, 'sorters_%d_%d.jsonl' % (n, w)), 'w') as f:
        for nm, c, names, cs in pop:
            d = c.to_json('sort', n, w); d['name'] = nm; d['also'] = names[1:6]; d['n_programs'] = len(names)
            f.write(json.dumps(d) + '\n')
            a = analyse(c, n, w, RS)
            rows.append({'name': nm, 'size': c.size, 'classes': a['classes'], 'losses': a['losses']})
    sets = [cs for _, _, _, cs in pop]
    from collections import Counter
    cnt = Counter(t for s in sets for t in s)
    lib = make_library(n, w)
    P_ = len(pop)
    common = [t for t, k in cnt.items() if k == P_]
    ninety = [t for t, k in cnt.items() if k >= 0.9 * P_ and k < P_]
    def desc_list(ts): return sorted(describe(t, lib, N, w) for t in ts)
    kinds = ['a_key', 'b_layer', 'c_input', 'd_affine']
    minloss = {}
    for kd in kinds:
        best = None
        for r in rows:
            for lab, (k2, l) in r['losses'].items():
                if k2 == kd and (best is None or l < best[0]): best = (l, lab, r['name'], r['size'], r['classes'])
        # also best per-circuit "worst-case over instances" is not needed; report min instance loss and
        # min over circuits of the max over instances
        mx = min(max(l for (k2, l) in r['losses'].values() if k2 == kd) for r in rows)
        mean_ = sum(l for r in rows for (k2, l) in r['losses'].values() if k2 == kd) / sum(1 for r in rows for (k2, l) in r['losses'].values() if k2 == kd)
        # per-layer for b
        minloss[kd] = {'min': best[0], 'at': best[1], 'circuit': best[2], 'size': best[3], 'classes': best[4],
                       'min_over_circuits_of_max_over_instances': mx, 'mean': round(mean_, 2)}
    perlayer = {}
    for j in range(w):
        for cv in (0, 1):
            lab = 'bit%d(all keys):=%d' % (j, cv)
            vals = [r['losses'][lab][1] for r in rows]
            perlayer[lab] = (min(vals), max(vals))
    perkey = {}
    for lab in rows[0]['losses']:
        if rows[0]['losses'][lab][0] == 'a_key':
            vals = [r['losses'][lab][1] for r in rows]; perkey[lab] = (min(vals), max(vals))
    top = sorted(((k / P_, t) for t, k in cnt.items()), reverse=True)[:40]
    top = [(round(f, 3), describe(t, lib, N, w)) for f, t in top]
    # per circuit: classes by deepest bit layer of the support, and by number of keys in support
    def supp(t):
        b = to_bits(t, 1 << N).reshape([2] * N)
        return [p for p in range(N) if (b[(slice(None),) * (N - 1 - p) + (0,)] != b[(slice(None),) * (N - 1 - p) + (1,)]).any()]
    sp = {t: supp(t) for t in cnt}
    deep = []
    for s_ in sets:
        d = [0] * w
        for t in s_: d[max(p % w for p in sp[t])] += 1
        deep.append(d)
    deepstat = [[min(d[L] for d in deep), round(sum(d[L] for d in deep) / P_, 1), max(d[L] for d in deep)] for L in range(w)]
    summ = {'top': top, 'deepest_layer_counts': deepstat, 'n': n, 'w': w, 'stats': stats, 'population': P_,
            'size': [min(r['size'] for r in rows), max(r['size'] for r in rows)],
            'classes': [min(r['classes'] for r in rows), max(r['classes'] for r in rows)],
            'minloss': minloss, 'perlayer': perlayer, 'perkey': perkey,
            'common': desc_list(common), 'ninety': desc_list(ninety),
            'common_count': len(common), 'ninety_count': len(ninety),
            'freq': sorted((round(k / P_, 3), describe(t, lib, N, w)) for t, k in cnt.items() if k < 0.9 * P_ and k >= 0.5 * P_)[::-1][:40],
            'best_sizes': sorted(rows, key=lambda r: r['size'])[0]['name']}
    json.dump({'summary': summ, 'rows': rows}, open(os.path.join(OUT, 'stats_%d_%d.json' % (n, w)), 'w'))
    print(json.dumps(summ, indent=1)[:3000], flush=True)
    return summ

def report():
    L = ['# Population of correct sorters: class counts, restriction losses, common functions\n',
         'Generated by `population.py --report` from `population/stats_n_w.json`; circuits in `population/sorters_n_w.jsonl`.\n',
         '## Conventions\n',
         '- Class = {f, ~f} of a gate wire truth table over all 2^(nw) inputs, normalised to value 0 at input 0 (as blockzero `Fam.norm`). '
         'Non-trivial = not constant and not an input literal (+-x_p). N(S) = number of distinct non-trivial classes of gate wires. '
         'After `simplify` (which merges equal/complementary wires) N(S) equals the gate count in every circuit here, so "classes" range = size range.',
         '- Input x_{i.j} = bit j (0 = MSB) of key i. Sorted output key m = m-th smallest.',
         '- Loss under restriction rho = N(S) - N(S|rho), N(S|rho) = distinct non-trivial classes of the gate functions restricted to rho '
         '(trivial = constants and the remaining input literals). This is the class count of the restricted circuit after function-merging simplification, no re-synthesis. '
         'Restrictions: (a) key i := 0^w or 1^w (all i); (b) bit layer j of every key := 0 or 1 (all j; layer 0 := 0 is the blockzero "top bits := 0"); '
         '(c) single input x_p := 0/1; (d) affine substitution x_p := x_q ^ c, all ordered pairs, c in {0,1}. '
         '(d) is my adaptation: blockzero/mask.py only uses (b) top bits := 0 (its masking gates are in a synthetic family, not applicable to a given circuit), so (d) is the closest circuit-level analogue.',
         '- "min" = smallest loss over all circuits and all instances of the restriction type; "minmax" = min over circuits of (max over instances of the type), i.e. the best worst-case loss.',
         '- Population = distinct sets of non-trivial classes (circuits with the same function set are merged; they restrict identically). '
         'Also shown: number of distinct (size, multiset of gate truth tables) keys, and number built.',
         '- Programs: bubble/insertion/selection/oddeven_transposition/batcher networks, odd-even-merge and insertion-merge mergesort networks (two splits), recursive insertion merge, '
         'random pruned correct networks (120 per cell, any pair or adjacent only) x comparators {generic, shared, box (w=2), msb1/msb2 MSB-first eq/gt scans, lsb/msb x xor-swap/mux-swap variants, random mixed per comparator}; '
         'rank sorter (all-pairs comparisons, one-hot rank, mux), and for w=1 FA-recursion and counting sorters. Each simplified and verified exhaustively.\n']
    L.append('## Per-cell summary\n')
    L.append('| cell | built | distinct fn sets | distinct spec key | size range | min loss a (key:=const) | min loss b (layer:=const) | min loss c (input:=const) | min loss d (x_p:=x_q^c) | common (all) | common (>=90%) |')
    L.append('|---|---|---|---|---|---|---|---|---|---|---|')
    cells = [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 1), (5, 1)]
    S = {}
    for n, w in cells:
        p = os.path.join(OUT, 'stats_%d_%d.json' % (n, w))
        if not os.path.exists(p): continue
        s = json.load(open(p))['summary']; S[n, w] = s
        m = s['minloss']
        f = lambda k: '%d (minmax %d)' % (m[k]['min'], m[k]['min_over_circuits_of_max_over_instances'])
        L.append('| (%d,%d) | %d | %d | %d | %d-%d | %s | %s | %s | %s | %d | %d |' % (n, w, s['stats']['built'], s['population'], s['stats']['distinct_spec_key'],
                 s['size'][0], s['size'][1], f('a_key'), f('b_layer'), f('c_input'), f('d_affine'), s['common_count'], s['ninety_count']))
    for (n, w), s in S.items():
        L.append('\n## Cell (n=%d, w=%d)\n' % (n, w))
        L.append('Population %d distinct function sets (of %d built); size/classes %d..%d; smallest circuit from `%s`.\n' % (s['population'], s['stats']['built'], s['size'][0], s['size'][1], s['best_sizes']))
        L.append('| restriction type | min loss | where (circuit) | min over circuits of max over instances | mean over all |')
        L.append('|---|---|---|---|---|')
        for k, nm in (('a_key', '(a) key := const'), ('b_layer', '(b) bit layer := const'), ('c_input', '(c) single input := const'), ('d_affine', '(d) x_p := x_q ^ c')):
            m = s['minloss'][k]
            L.append('| %s | %d | %s in `%s` (size %d) | %d | %.1f |' % (nm, m['min'], m['at'], m['circuit'], m['size'], m['min_over_circuits_of_max_over_instances'], m['mean']))
        L.append('\nLoss range [min, max] over the population per bit layer (:=0 and :=1 identical): ' +
                 '; '.join('layer %d: %s' % (j, s['perlayer']['bit%d(all keys):=0' % j]) for j in range(w)) + '.')
        L.append('Loss range per key := all-0 / all-1: ' + '; '.join('%s %s' % (k, v) for k, v in s['perkey'].items()) + '.\n')
        L.append('Classes by deepest bit layer in their support [min, mean, max over population]: ' + '; '.join('layer<=%d only-deepest=%d: %s' % (j, j, v) for j, v in enumerate(s['deepest_layer_counts'])) + '.\n')
        L.append('Common to ALL %d sorters (%d classes): ' % (s['population'], s['common_count']) + '; '.join('`%s`' % x for x in s['common']) + '.\n')
        L.append('In >=90%% but not all (%d): ' % s['ninety_count'] + ('; '.join('`%s`' % x for x in s['ninety']) if s['ninety'] else 'none') + '.\n')
        L.append('Most frequent non-universal classes (frequency, description): ' + '; '.join('%.2f `%s`' % (f_, d) for f_, d in s['top'] if f_ < 1)[:1500].rsplit(';', 1)[0] + '.\n')
    pat = os.path.join(HERE, 'patterns.txt')
    if os.path.exists(pat): L.append(open(pat).read())
    open(os.path.join(HERE, 'results_population.md'), 'w').write('\n'.join(L) + '\n')

if __name__ == '__main__' and sys.argv[1:] == ['--report']:
    report(); sys.exit()
if __name__ == '__main__':
    cells = [tuple(map(int, a.split(','))) for a in sys.argv[1:]] or [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 1), (5, 1)]
    for n, w in cells:
        run_cell(n, w)
