"""Layer menu for n keys of width wp (= w+1): items leave an exact sorter of the wp-1 kept layers.
Variable i*wp+j = bit j (0 = MSB) of key i; layer j = {i*wp+j : i<n}.
Circuit format (kf): {'n','w'(=wp),'gates':[(op4,a,b)],'outputs'}; wires 0..V-1 inputs, V+t gate t, -1 = const 0.
Item: dict(name,type,j,kept,rho) ; rho: var -> ('c',0|1) | ('v',u,neg)."""
import numpy as np, itertools, sys, os, json, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf

AND = (0, 0, 0, 1); OR = (0, 1, 1, 1); XOR = (0, 1, 1, 0); ANDN = (0, 0, 1, 0)  # a & ~b

# ------------------------------------------------------------------ residual cube
def residual_idx(V, rho):
    """returns (idx: original-input index for every residual assignment, surv list). Residual var k=surv[k] is bit (m-1-k) of r;
    original input index convention of kf.inputs: variable v is bit V-1-v."""
    surv = [v for v in range(V) if v not in rho]; m = len(surv); R = 1 << m
    r = np.arange(R, dtype=np.int64)
    val = {v: (r >> (m - 1 - k)) & 1 for k, v in enumerate(surv)}
    for v, s in rho.items():
        val[v] = np.full(R, s[1], dtype=np.int64) if s[0] == 'c' else None
    for v, s in rho.items():
        if s[0] == 'v': val[v] = val[s[1]] ^ s[2]
    idx = np.zeros(R, dtype=np.int64)
    for v in range(V): idx |= val[v] << (V - 1 - v)
    return idx, surv

def valid_item(n, wp, it):
    """brute force: sorter-of-full-keys output, restricted to kept layers, equals sort of kept-layer values (as functions of residual vars)"""
    V = n * wp; idx, surv = residual_idx(V, it['rho']); kept = it['kept']
    keys = np.stack([sum(((idx >> (V - 1 - (i * wp + j))) & 1) << (wp - 1 - j) for j in range(wp)) for i in range(n)])
    full_sorted = np.sort(keys, axis=0)
    def kv(x): return sum(((x >> (wp - 1 - j)) & 1) << (len(kept) - 1 - t) for t, j in enumerate(kept))
    return bool(np.array_equal(kv(full_sorted), np.sort(kv(keys), axis=0))) and \
        all(not (v in it['rho'] and False) for v in range(V))

def make_items(n, wp, neg=True, check=True):
    items = []; L = lambda j: [i * wp + j for i in range(n)]
    for j in range(wp):
        kept = [x for x in range(wp) if x != j]
        for c in (0, 1):
            items.append(dict(name=f'Z{j}={c}', type='Z', j=j, kept=kept, rho={v: ('c', c) for v in L(j)}))
        items.append(dict(name=f'EQ{j}=u', type='EQx', j=j, kept=kept, rho={v: ('v', L(j)[0], 0) for v in L(j)[1:]}))
        for u in range(V_ := n * wp):
            if u in L(j): continue
            for ng in ((0, 1) if neg else (0,)):
                items.append(dict(name=f'EQ{j}={"~" if ng else ""}x{u // wp}.{u % wp}', type='EQv', j=j, kept=kept,
                                  rho={v: ('v', u, ng) for v in L(j)}))
        for k in range(wp):
            if k == j: continue
            for ng in ((0, 1) if neg else (0,)):
                items.append(dict(name=f'D{j}<-{"~" if ng else ""}{k}', type='Dn' if ng else 'D', j=j, kept=kept,
                                  rho={i * wp + j: ('v', i * wp + k, ng) for i in range(n)}))
    if check: items = [it for it in items if valid_item(n, wp, it)]
    return items

# ------------------------------------------------------------------ evaluation / kills
def _norm_rows(M):
    M = M ^ M[:, :1]
    return np.packbits(M, axis=1)

class Ctx:
    def __init__(self, n, wp, items=None):
        self.n, self.wp = n, wp; self.V = n * wp
        self.items = items if items is not None else make_items(n, wp)
        self.pre = []
        X = kf.inputs(n, wp)
        for it in self.items:
            idx, surv = residual_idx(self.V, it['rho'])
            fr = np.stack([X[v][idx] for v in range(self.V)])   # images of ALL variables (substituted ones included)
            trv = {np.packbits(np.zeros(len(idx), np.uint8)).tobytes()}
            for row in _norm_rows(fr): trv.add(row.tobytes())
            self.pre.append((idx, trv))
    def N_and_kills(self, c, check=True):
        cols = kf.evaluate(c)
        if check: assert kf.sort_ok(c, cols), 'not a sorter'
        return self.from_cols(np.stack(cols[self.V:]), cols[:self.V])
    def from_cols(self, G, inputs):
        V = self.V
        P0 = _norm_rows(G)
        triv0 = {np.packbits(np.zeros(G.shape[1], np.uint8)).tobytes()} | {r.tobytes() for r in _norm_rows(np.stack(inputs))}
        N0 = len({r.tobytes() for r in P0} - triv0)
        ks = []
        for idx, trv in self.pre:
            P = _norm_rows(G[:, idx])
            N1 = len({r.tobytes() for r in P} - trv)
            ks.append(N0 - N1)
        return N0, ks
    def report(self, c, check=True):
        N0, ks = self.N_and_kills(c, check)
        zk = [(k, it['name']) for k, it in zip(ks, self.items) if it['type'] == 'Z']
        mk = max((k, it['name']) for k, it in zip(ks, self.items))
        bt = {}
        for k, it in zip(ks, self.items): bt[it['type']] = max(bt.get(it['type'], -1), k)
        return dict(N=N0, zmax=max(zk)[0], zarg=max(zk)[1], mmax=mk[0], marg=mk[1], bytype=bt,
                    mmin=min(ks), nitems=len(ks), ks=ks)

# ------------------------------------------------------------------ circuit building
class Bd:
    def __init__(s, n, wp): s.n, s.wp, s.V, s.g = n, wp, n * wp, []
    def add(s, op, a, b): s.g.append((tuple(op), a, b)); return s.V + len(s.g) - 1
    def circuit(s, outs): return {'n': s.n, 'w': s.wp, 'gates': s.g, 'outputs': outs}

def gt_ripple(bd, A, B, t):
    w = len(A); gt = bd.add(ANDN, A[w - 1], B[w - 1])
    for j in range(w - 2, -1, -1):
        u = bd.add(XOR, A[j], gt); v = bd.add(AND, u, t[j]); gt = bd.add(XOR, v, gt)
    return gt

def gt_prefix(bd, A, B, t):
    w = len(A); gt = bd.add(ANDN, A[0], B[0])
    if w == 1: return gt
    eq = bd.add((1, 0, 0, 1), A[0], B[0])
    for j in range(1, w):
        d = bd.add(ANDN, A[j], B[j]); x = bd.add(AND, eq, d); gt = bd.add(OR, gt, x)
        if j < w - 1: eq = bd.add(ANDN, eq, t[j])
    return gt

def comparator(bd, A, B, style):
    """style: 'xor' (ripple gt, xor swap), 'mux' (ripple gt, mux swap), 'pxor' (prefix gt, xor swap), 'pmux'"""
    w = len(A); t = [bd.add(XOR, A[j], B[j]) for j in range(w)]
    gt = (gt_ripple if style in ('xor', 'mux') else gt_prefix)(bd, A, B, t)
    if style in ('xor', 'pxor'):
        p = [bd.add(AND, gt, t[j]) for j in range(w)]
        return [bd.add(XOR, A[j], p[j]) for j in range(w)], [bd.add(XOR, B[j], p[j]) for j in range(w)]
    mn = []; mx = []
    for j in range(w):
        d = bd.add(ANDN, A[j], gt); e = bd.add(AND, B[j], gt); mn.append(bd.add(OR, d, e))
        d2 = bd.add(AND, A[j], gt); e2 = bd.add(ANDN, B[j], gt); mx.append(bd.add(OR, d2, e2))
    return mn, mx

def network_circuit(n, wp, net, style):
    bd = Bd(n, wp); K = [[i * wp + j for j in range(wp)] for i in range(n)]
    for a, b in net: K[a], K[b] = comparator(bd, K[a], K[b], style)
    return bd.circuit([x for k in K for x in k])

def rank_circuit(n, wp, style='ripple'):
    """shared comparison: one comparison bit per pair, unary position counters, AND-OR selection"""
    bd = Bd(n, wp); K = [[i * wp + j for j in range(wp)] for i in range(n)]
    NOT = (1, 1, 0, 0); gt = {}
    for i in range(n):
        for j in range(i + 1, n):
            t = [bd.add(XOR, K[i][b], K[j][b]) for b in range(wp)]
            gt[i, j] = (gt_ripple if style == 'ripple' else gt_prefix)(bd, K[i], K[j], t)   # key_i > key_j
    ngt = {}
    def bef(j, i):   # key j placed before key i (stable order)
        if j < i:
            if (j, i) not in ngt: ngt[j, i] = bd.add(NOT, gt[j, i], gt[j, i])
            return ngt[j, i]
        return gt[i, j]
    ONE = 'one'
    def OR2(a, b):
        if a is None: return b
        if b is None: return a
        return bd.add(OR, a, b)
    def AND2(a, b):
        if a is None or b is None: return None
        if a == ONE: return b
        if b == ONE: return a
        return bd.add(AND, a, b)
    sel = []
    for i in range(n):
        bs = [bef(j, i) for j in range(n) if j != i]
        cur = {0: ONE}
        for b in bs:
            nxt = {0: ONE}
            for k in range(1, len(bs) + 1):
                hold = cur.get(k); inc = cur.get(k - 1)
                term = None if inc is None else AND2(inc, b)
                nxt[k] = ONE if ONE in (hold, term) else OR2(hold, term)
            cur = nxt
        sel.append(cur)
    outs = [[None] * wp for _ in range(n)]
    for p in range(n):
        s = []
        for i in range(n):
            ge = sel[i].get(p); gn = sel[i].get(p + 1)
            if ge is None: s.append(None); continue
            if gn is None: s.append(ge)
            elif ge == ONE: s.append(bd.add(NOT, gn, gn))
            else: s.append(bd.add(ANDN, ge, gn))
        for b in range(wp):
            acc = None
            for i in range(n):
                if s[i] is None: continue
                x = K[i][b] if s[i] == ONE else bd.add(AND, s[i], K[i][b])
                acc = x if acc is None else bd.add(OR, acc, x)
            outs[p][b] = acc
    return bd.circuit([x for k in outs for x in k])

def all_networks(n, size):
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
    res = []
    for net in itertools.product(pairs, repeat=size):
        ok = True
        for x in range(1 << n):
            v = [(x >> i) & 1 for i in range(n)]
            for a, b in net:
                if v[a] > v[b]: v[a], v[b] = v[b], v[a]
            if any(v[i] > v[i + 1] for i in range(n - 1)): ok = False; break
        if ok: res.append(net)
    return res

def add_redundant(c, extra, rng):
    c = {'n': c['n'], 'w': c['w'], 'gates': list(c['gates']), 'outputs': list(c['outputs'])}
    V = c['n'] * c['w']
    for _ in range(extra):
        tot = V + len(c['gates']); a = rng.randrange(tot); b = rng.randrange(tot)
        if a == b: continue
        c['gates'].append((rng.choice([AND, OR, XOR, ANDN, (0, 1, 0, 0), (1, 0, 0, 0), (1, 1, 1, 0)]), a, b))
    return c
