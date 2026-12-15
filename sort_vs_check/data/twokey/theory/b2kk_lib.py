"""b2kk: semantic kill' of fixing ONE WHOLE KEY (key k := c^w) for B2 sorters, n-key w-bit.
Circuit format (data/machine/circuits): n,w,gates=[[a,b,tt]],outputs; wires 0..nw-1 inputs (key i bit j at i*w+j, j=0 MSB), gate g = wire nw+g.
Two evaluation modes giving wire -> class id (None = trivial: constant or free literal):
  'sem'    exhaustive truth tables (numpy bit-packed uint64), classes = functions up to complement (needs n*w <= 24)
  'struct' sample-free structural propagation with hash-consing + free negation (any size); classes = nodes
N(S) = # nontrivial distinct classes among live gates of the unfixed circuit.  Residual outputs: c=0 -> ranks 1..n-1, c=1 -> ranks 0..n-2.
M = min valid subfamily (every member has a gate whose inputs are trivial or in the family; residual outputs derivable); kill' = N - M.
cone = reverse-delete upper bound on M (so N-cone is a LOWER bound on kill'), exact = RC2 MaxSAT with loop nogoods."""
import sys, os, time, random, hashlib, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
MACH = os.path.join(HERE, '..', '..', 'machine')
sys.path.insert(0, MACH)

def load(path):
    d = json.load(open(path))
    return dict(n=d['n'], w=d['w'], gates=[list(g) for g in d['gates']], outputs=list(d['outputs']))

def live(C):
    N = C['n'] * C['w']; need = set(C['outputs'])
    for gi in range(len(C['gates']) - 1, -1, -1):
        if N + gi in need: need.add(C['gates'][gi][0]); need.add(C['gates'][gi][1])
    return [gi for gi in range(len(C['gates'])) if N + gi in need]

# ---------------------------------------------------------------- semantic mode
def var_words(V):
    """packed truth tables of V variables over 2^V rows (row bit p = var p)"""
    nw = max(1, (1 << V) // 64); out = []
    for p in range(V):
        if p < 6:
            pat = 0
            for r in range(64):
                if (r >> p) & 1: pat |= 1 << r
            out.append(np.full(nw, pat, dtype=np.uint64))
        else:
            idx = np.arange(nw, dtype=np.uint64)
            out.append(np.where((idx >> np.uint64(p - 6)) & np.uint64(1), np.uint64(2**64 - 1), np.uint64(0)).astype(np.uint64))
    return out

def sim(C, ins, FULL):
    v = list(ins)
    for a, b, tt in C['gates']:
        x, y = v[a], v[b]; r = None
        terms = []
        if tt[0]: terms.append(~x & ~y)
        if tt[1]: terms.append(~x & y)
        if tt[2]: terms.append(x & ~y)
        if tt[3]: terms.append(x & y)
        if not terms: r = np.zeros_like(x)
        else:
            r = terms[0]
            for t in terms[1:]: r = r | t
        v.append(r)
    return v

def key_of(arr):
    a = arr
    if int(a[0]) & 1: a = ~a
    return hashlib.blake2b(a.tobytes(), digest_size=16).digest()

def classes_sem(C, fixed):
    """fixed: dict input pos -> 0/1.  returns (cls: wire -> id or None, number of nontrivial classes among live gates, ids)"""
    n, w = C['n'], C['w']; N = n * w; free = [p for p in range(N) if p not in fixed]; V = len(free)
    vw = var_words(max(V, 6)); nw = vw[0].shape[0]
    ins = []; q = 0
    for p in range(N):
        if p in fixed: ins.append(np.full(nw, 2**64 - 1 if fixed[p] else 0, dtype=np.uint64))
        else: ins.append(vw[q]); q += 1
    v = sim(C, ins, None)
    zero = key_of(np.zeros(nw, dtype=np.uint64))
    triv = {zero}; triv |= {key_of(vw[q]) for q in range(V)}
    ids = {}; cls = {}
    LV = live(C)
    for wi in range(N):
        cls[wi] = None
    for gi in LV:
        k = key_of(v[N + gi])
        cls[N + gi] = None if k in triv else ids.setdefault(k, len(ids))
    return cls, len(ids)

# ---------------------------------------------------------------- structural mode
def classes_struct(C, fixed):
    n, w = C['n'], C['w']; N = n * w
    nodes = {}                      # key -> id
    val = {}                        # wire -> ('c',0/1) or (id, neg)
    triv_ids = set(); nid = [0]
    def newnode(key, triv=False):
        if key in nodes: return nodes[key]
        nodes[key] = nid[0]; nid[0] += 1
        if triv: triv_ids.add(nodes[key])
        return nodes[key]
    for p in range(N):
        val[p] = ('c', fixed[p]) if p in fixed else (newnode(('in', p), True), 0)
    cls = {p: None for p in range(N)}
    LV = live(C); gi_cls = {}
    for gi in LV:
        a, b, tt = C['gates'][gi]; A, B = val[a], val[b]
        if A[0] == 'c' or B[0] == 'c':
            if A[0] == 'c' and B[0] == 'c':
                res = ('c', tt[2 * A[1] + B[1]])
            elif A[0] == 'c':
                r0, r1 = tt[2 * A[1] + 0], tt[2 * A[1] + 1]       # as function of B's value u
                res = ('c', r0) if r0 == r1 else (B[0], B[1] ^ (1 if r0 == 1 else 0))
            else:
                r0, r1 = tt[0 + B[1]], tt[2 + B[1]]
                res = ('c', r0) if r0 == r1 else (A[0], A[1] ^ (r0 == 1))
            # fix: for r(u)=u (r0=0,r1=1): value = node^neg of B ; B[1] folded already as the stored polarity
        elif A[0] == B[0]:
            rv = []
            for u in (0, 1):
                x = u ^ A[1]; y = u ^ B[1]; rv.append(tt[2 * x + y])
            res = ('c', rv[0]) if rv[0] == rv[1] else (A[0], 1 if rv[0] == 1 else 0)
        else:
            # table over node values: t[u][v] = tt[2*(u^na)+(v^nb)]
            t = [[tt[2 * (u ^ A[1]) + (vv ^ B[1])] for vv in (0, 1)] for u in (0, 1)]
            ia, ib = A[0], B[0]
            if ia > ib:
                ia, ib = ib, ia; t = [[t[vv][u] for vv in (0, 1)] for u in (0, 1)]
            neg = t[0][0]
            if neg: t = [[1 - x for x in r] for r in t]
            key = ('g', ia, ib, t[0][0], t[0][1], t[1][0], t[1][1])
            res = (newnode(key), neg)
        val[N + gi] = res
        if res[0] == 'c': cls[N + gi] = None
        else: cls[N + gi] = None if res[0] in triv_ids else res[0]
    # renumber
    ren = {}
    for k in list(cls):
        if cls[k] is not None: cls[k] = ren.setdefault(cls[k], len(ren))
    return cls, len(ren)

# ---------------------------------------------------------------- the kill' machinery
class Img:
    def __init__(s, C, k, c, mode, base=None):
        n, w = C['n'], C['w']; N = n * w; s.C = C; s.k = k; s.c = c
        fixed = {k * w + j: c for j in range(w)}
        f = classes_sem if mode == 'sem' else classes_struct
        if base is None: base = f(C, {})
        s.Nclasses = base[1]
        cls, nc = f(C, fixed); s.cls = cls; s.ncls = nc
        s.opts = {y: set() for y in range(nc)}
        for gi in live(C):
            a, b, tt = C['gates'][gi]; y = cls[N + gi]
            if y is None: continue
            ins = frozenset(x for x in (cls.get(a), cls.get(b)) if x is not None)
            if y in ins: continue
            s.opts[y].add(ins)
        outs = C['outputs']
        res = outs[w:] if c == 0 else outs[:len(outs) - w]
        s.outs = sorted({cls[o] for o in res if cls.get(o) is not None})
        s.kill_syn = s.Nclasses - nc          # N - #nontrivial image classes (all)
        s.reach = s._reach()
        s.kill_cone_all = s.Nclasses - len(s.reach)   # b2kf-style: classes in backward cone of residual outputs

    def _reach(s):
        reach = set(); st = list(s.outs)
        while st:
            y = st.pop()
            if y in reach: continue
            reach.add(y)
            for o in s.opts[y]: st.extend(o)
        return reach

    def lfp(s, allowed):
        got = set(); ch = True
        while ch:
            ch = False
            for y in allowed:
                if y in got: continue
                if any(all(x in got for x in o) for o in s.opts[y]): got.add(y); ch = True
        return got

    def valid(s, C): return set(s.outs) <= s.lfp(C)

    def cone(s, restarts=6, seed=0):
        rnd = random.Random(seed); best = None
        for r in range(restarts):
            Cc = set(s.reach)
            order = [y for y in Cc if y not in s.outs]
            if r == 0: order.sort(key=lambda y: len(s.opts[y]))
            else: rnd.shuffle(order)
            for y in order:
                Cc.discard(y)
                if not s.valid(Cc): Cc.add(y)
            Cc = s.trim(Cc)
            if best is None or len(Cc) < len(best): best = Cc
        return len(best), best

    def trim(s, C):
        gs = set(); how = {}; ch = True
        while ch:
            ch = False
            for y in C:
                if y in gs: continue
                for o in s.opts[y]:
                    if all(x in gs for x in o): gs.add(y); how[y] = o; ch = True; break
        need = set(); st = list(s.outs)
        while st:
            y = st.pop()
            if y in need: continue
            need.add(y); st.extend(how[y])
        return need

    def exact(s, tmax=60):
        from pysat.formula import WCNF
        from pysat.examples.rc2 import RC2
        t0 = time.time(); ys = sorted(s.reach); v = {y: i + 1 for i, y in enumerate(ys)}; nv = len(ys)
        w = WCNF()
        for y in ys:
            if y in s.outs: w.append([v[y]])
            w.append([-v[y]], weight=1); ors = []; free = False
            for o in s.opts[y]:
                o = frozenset(o)
                if not o: free = True; break
                nv += 1; ors.append(nv)
                for x in o: w.append([-nv, v[x]])
            if free: continue
            w.append([-v[y]] + ors)
        while True:
            if time.time() - t0 > tmax: return None
            r = RC2(w); m = r.compute(); r.delete()
            if m is None: return None
            Cc = {y for y in ys if m[v[y] - 1] > 0}; got = s.lfp(Cc); bad = Cc - got
            if not bad and set(s.outs) <= got: return len(Cc)
            ext = []
            for y in bad:
                for o in s.opts[y]:
                    if not (set(o) & bad):
                        nv += 1
                        for x in o: w.append([-nv, v[x]])
                        ext.append(nv)
            for y in bad: w.append([-v[y]] + ext)

def kill_table(C, mode, exact_t=40, restarts=6):
    n, w = C['n'], C['w']; N = n * w
    f = classes_sem if mode == 'sem' else classes_struct
    base = f(C, {}); rows = []
    for k in range(n):
        for c in (0, 1):
            I = Img(C, k, c, mode, base)
            cn, _ = I.cone(restarts)
            ex = I.exact(exact_t) if exact_t else None
            M = ex if ex is not None else cn
            rows.append(dict(k=k, c=c, N=I.Nclasses, kill_syn=I.kill_syn, kill_cone=I.kill_cone_all, M_cone=cn,
                             M_exact=ex, kprime=I.Nclasses - M, exact=ex is not None, nres_in=len(I.outs)))
    return base[1], rows

# ---------------------------------------------------------------- circuit builders
class B:
    def __init__(s, n, w): s.n, s.w, s.N = n, w, n * w; s.gates = []
    def g(s, a, b, tt): s.gates.append([a, b, list(tt)]); return s.N + len(s.gates) - 1
AND = [0, 0, 0, 1]; OR = [0, 1, 1, 1]; XOR = [0, 1, 1, 0]

def ripple_cmp(Bd, A, Bw, c2=None):
    w = len(A); d = [Bd.g(A[j], Bw[j], XOR) for j in range(w)]
    gt = A[w - 1]
    for j in range(w - 2, -1, -1):
        t = Bd.g(A[j], gt, XOR); t = Bd.g(d[j], t, AND); gt = Bd.g(gt, t, XOR)
    p = [Bd.g(gt, d[j], AND) for j in range(w)]
    return [Bd.g(A[j], p[j], XOR) for j in range(w)], [Bd.g(Bw[j], p[j], XOR) for j in range(w)]

def sorter2_cmp(c2):
    """comparator from a stored 2-key w-bit sorter circuit"""
    def f(Bd, A, Bw):
        w = len(A); m = {}
        for i in range(w): m[i] = A[i]; m[w + i] = Bw[i]
        for gi, (a, b, tt) in enumerate(c2['gates']): m[2 * w + gi] = Bd.g(m[a], m[b], tt)
        o = c2['outputs']; return [m[x] for x in o[:w]], [m[x] for x in o[w:]]
    return f

def net_circuit(n, w, pairs, cmpf):
    Bd = B(n, w); wires = [[i * w + j for j in range(w)] for i in range(n)]
    for (i, j) in pairs:
        mn, mx = cmpf(Bd, wires[i], wires[j]); wires[i], wires[j] = mn, mx
    return dict(n=n, w=w, gates=Bd.gates, outputs=[x for key in wires for x in key])

NET5 = [(0, 1), (3, 4), (2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (1, 3), (1, 2)]
def batcher(n):
    import programs as P
    return P.net_batcher(n)
def insertion(n):
    import programs as P
    return P.net_insertion(n)

def masked(C, layers=1):
    """mask variant: first replace the top `layers` bit-layers of all keys by a chain of XOR-masked wires
    z_i = x_i ^ x_{i+1} (i<n-1), z_{n-1} = x_{n-1}; recover x_i = z_i ^ z_{i+1} ^ ... ^ z_{n-1} by prefix chain from the end (n-1 gates);
    the sorter is then run on the recovered wires.  Functionally the same sorter; every sorter-input wire depends on all later keys."""
    n, w = C['n'], C['w']; N = n * w
    Bd = B(n, w); m = {}
    rec = {}
    for j in range(layers):
        z = [Bd.g(i * w + j, (i + 1) * w + j, XOR) for i in range(n - 1)] + [(n - 1) * w + j]
        acc = z[n - 1]; rec[(n - 1, j)] = acc
        for i in range(n - 2, -1, -1):
            acc = Bd.g(z[i], acc, XOR); rec[(i, j)] = acc
    for p in range(N):
        i, j = divmod(p, w); m[p] = rec.get((i, j), p)
    for gi, (a, b, tt) in enumerate(C['gates']): m[N + gi] = Bd.g(m[a], m[b], tt)
    return dict(n=n, w=w, gates=Bd.gates, outputs=[m[o] for o in C['outputs']])

def to_dict(c):
    return dict(n=None, w=None, gates=c.gates, outputs=c.outputs)

def circuits(n, w, which=None):
    """dict name -> circuit dict for (n,w): machine sort, nets with ripple and 7w-4 comparators, bucket (small), masked machine"""
    out = {}
    p = os.path.join(MACH, 'circuits', f'sort_{n}_{w}.json')
    if os.path.exists(p): out['machine'] = load(p)
    c2p = os.path.join(MACH, 'circuits', f'sort_2_{w}.json')
    c2 = load(c2p)
    nets = {'batcher': batcher(n), 'insertion': insertion(n)}
    if n == 5: nets['opt9'] = NET5
    for nm, net in nets.items():
        out[f'net_{nm}_cmp{len(c2["gates"])}'] = net_circuit(n, w, net, sorter2_cmp(c2))
        out[f'net_{nm}_ripple'] = net_circuit(n, w, net, ripple_cmp)
    if (1 << w) * n <= 4096 and w <= 4:
        import tricks as T
        c, _ = T.build_bucket(n, w)
        out['bucket'] = dict(n=n, w=w, gates=[list(g) for g in c.gates], outputs=list(c.outputs))
    if 'machine' in out: out['masked1_machine'] = masked(out['machine'], 1)
    return out
