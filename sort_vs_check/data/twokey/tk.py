"""Two-key (n=2) class counting under substitutions.
Circuit: dict n=2, w, gates=[(op4,a,b)] (wires 0..V-1 inputs, V = 2w; var i = a_i (i<w), w+i = b_i; bit 0 = MSB), outputs list of 2w wires
(min bits MSB first, then max bits).
Substitution rho: dict var -> ('c', 0|1) or ('v', u, neg)  (u a surviving variable; neg=1 means complement).
Item: dict name, rho, kept (layers kept; sorter of len(kept) bits must remain)."""
import numpy as np, itertools, json, random, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kf

AND = (0, 0, 0, 1); OR = (0, 1, 1, 1); XOR = (0, 1, 1, 0)

def load_json_circs(path):
    out = []
    for c in json.load(open(path)):
        out.append({'n': c['n'], 'w': c['w'], 'gates': [(tuple(op), a, b) for a, b, op in c['gates']], 'outputs': c['outputs']})
    return out

def eval_circ(c):
    cols = kf.evaluate(c)
    return cols

def sort_ok(c, cols=None):
    cols = cols or kf.evaluate(c); return kf.sort_ok(c, cols)

def norm(t): return kf.norm(t)

def N_of(cols, V):
    triv = kf.trivset(cols[:V]); return kf.nclasses(cols[V:], triv)

# ---- substitutions
def restricted(c, cols, rho):
    """returns (cols_res list of residual-function arrays for all wires, nres, survivors)"""
    w = c['w']; V = 2 * w
    surv = [v for v in range(V) if v not in rho]
    m = len(surv); R = 1 << m
    r = np.arange(R, dtype=np.int64)
    val = {}
    for k, v in enumerate(surv): val[v] = ((r >> (m - 1 - k)) & 1)
    for v, s in rho.items():
        if s[0] == 'c': val[v] = np.full(R, s[1], dtype=np.int64)
        else: val[v] = val[s[1]] ^ s[2]
    idx = np.zeros(R, dtype=np.int64)
    for v in range(V): idx |= val[v] << (V - 1 - v)
    return [col[idx] for col in cols], surv

def counts(c, cols, rho):
    V = 2 * c['w']
    N0 = N_of(cols, V)
    rc, surv = restricted(c, cols, rho)
    free = [rc[v] for v in surv]
    triv = kf.trivset(free) if free else {norm(np.zeros_like(rc[0]))}
    triv.add(norm(np.zeros_like(rc[0])))
    N1 = kf.nclasses(rc[V:], triv)
    return N0, N1

def kills(c, cols, rho):
    N0, N1 = counts(c, cols, rho); return N0 - N1

def dying(c, cols, rho):
    """list of (gate idx) groups: classes with their images; returns dict class_rep_gate -> image ('triv' or restricted-class id)"""
    V = 2 * c['w']; rc, surv = restricted(c, cols, rho)
    free = [rc[v] for v in surv]
    triv = kf.trivset(free) if free else set(); triv.add(norm(np.zeros_like(rc[0])))
    triv0 = kf.trivset(cols[:V])
    reps = {}
    for gi, t in enumerate(cols[V:]):
        n0 = norm(t)
        if n0 in triv0 or n0 in reps: continue
        reps[n0] = gi + V
    img = {}
    for n0, wi in reps.items():
        n1 = norm(rc[wi]); img[wi] = 'triv' if n1 in triv else n1
    return img

# ---- target check: does F|rho contain sorter of kept layers?
def target_funcs(c, rho, kept):
    """exact functions of sort(a_kept, b_kept) as arrays over residual assignments"""
    w = c['w']; V = 2 * w
    surv = [v for v in range(V) if v not in rho]; m = len(surv); R = 1 << m
    r = np.arange(R, dtype=np.int64)
    if any(v not in surv for i in kept for v in (i, w + i)): return None
    A = [((r >> (m - 1 - surv.index(i))) & 1) for i in kept]
    B = [((r >> (m - 1 - surv.index(w + i))) & 1) for i in kept]
    av = np.zeros(R, dtype=np.int64); bv = np.zeros(R, dtype=np.int64); L = len(kept)
    for x in A: av = av * 2 + x
    for x in B: bv = bv * 2 + x
    mn = np.minimum(av, bv); mx = np.maximum(av, bv)
    return [((mn >> (L - 1 - j)) & 1).astype(np.uint8) for j in range(L)] + [((mx >> (L - 1 - j)) & 1).astype(np.uint8) for j in range(L)]

def residual_has_sorter(c, cols, rho, kept):
    """(all targets are exact output-wire values, all targets appear exactly among gates/inputs)"""
    V = 2 * c['w']; rc, surv = restricted(c, cols, rho)
    T = target_funcs(c, rho, kept)
    if T is None: return (False, False)
    L = len(kept); w = c['w']
    outs = c['outputs']
    # output wire j of min, w+j of max in the original; with kept layers: positions kept
    want_out = [outs[j] for j in kept] + [outs[w + j] for j in kept]
    ok_out = all(np.array_equal(rc[wi], t) for wi, t in zip(want_out, T))
    have = {t.tobytes() for t in rc}
    ok_any = all(t.tobytes() in have for t in T)
    return ok_out, ok_any

# ---- menu
def menu(w, neg_dup=True, eq_vars=True):
    items = []
    A = lambda i: i; B = lambda i: w + i
    for j in range(w):
        kept = [i for i in range(w) if i != j]
        for cc in (0, 1):
            items.append({'name': f'Z{j}={cc}', 'type': 'Z', 'j': j, 'c': cc, 'kept': kept,
                          'rho': {A(j): ('c', cc), B(j): ('c', cc)}})
        # equal bits: a_j = b_j = fresh x
        items.append({'name': f'EQ{j}=x', 'type': 'EQx', 'j': j, 'kept': kept, 'rho': {B(j): ('v', A(j), 0)}})
        if eq_vars:
            for u in range(2 * w):
                if u % w == j: continue
                items.append({'name': f'EQ{j}={"ab"[u//w]}{u%w}', 'type': 'EQv', 'j': j, 'u': u, 'kept': kept,
                              'rho': {A(j): ('v', u, 0), B(j): ('v', u, 0)}})
        for k in range(w):
            if k == j or (k > j + 1): continue   # j<k, k>j+1 FAILS brute-force verification (middle bit decides first)
            items.append({'name': f'D{j}<-{k}', 'type': 'D', 'j': j, 'k': k, 'kept': kept,
                          'rho': {A(j): ('v', A(k), 0), B(j): ('v', B(k), 0)}})
            if neg_dup and j > k:
                items.append({'name': f'Dn{j}<-{k}', 'type': 'Dn', 'j': j, 'k': k, 'kept': kept,
                              'rho': {A(j): ('v', A(k), 1), B(j): ('v', B(k), 1)}})
    return items

def menu2(w):
    """two-layer peels (kept has w-2 layers); const/const, const/dup, dup/dup"""
    items = []
    A = lambda i: i; B = lambda i: w + i
    for j1, j2 in itertools.combinations(range(w), 2):
        kept = [i for i in range(w) if i not in (j1, j2)]
        if not kept: continue
        opts = lambda j: [('Z%d=%d' % (j, cc), {A(j): ('c', cc), B(j): ('c', cc)}) for cc in (0, 1)] + \
            [('D%d<-%d' % (j, k), {A(j): ('v', A(k), 0), B(j): ('v', B(k), 0)}) for k in kept]
        for (n1, r1), (n2, r2) in itertools.product(opts(j1), opts(j2)):
            rho = dict(r1); rho.update(r2)
            items.append({'name': n1 + '+' + n2, 'kept': kept, 'rho': rho})
    return items

def run_menu(c, items, cols=None, verify=True):
    cols = cols or kf.evaluate(c)
    res = []
    for it in items:
        k = kills(c, cols, it['rho'])
        v = residual_has_sorter(c, cols, it['rho'], it['kept']) if verify else None
        res.append((it['name'], k, v))
    return res

# ---- constructions
class Bd:
    def __init__(s, w): s.w = w; s.V = 2 * w; s.g = []
    def add(s, op, a, b): s.g.append((tuple(op), a, b)); return s.V + len(s.g) - 1

def ripple(w, variant=0, rng=None, extra=0):
    """ripple comparator + swap. variants: 0 = xor-swap (7w-2), 1 = mux swap. extra random redundant gates."""
    bd = Bd(w); A = list(range(w)); Bk = [w + i for i in range(w)]
    if w == 1:
        mn = [bd.add(AND, 0, 1)]; mx = [bd.add(OR, 0, 1)]
        return {'n': 2, 'w': 1, 'gates': bd.g, 'outputs': mn + mx}
    t = [bd.add(XOR, A[j], Bk[j]) for j in range(w)]
    gt = bd.add((0, 0, 1, 0), A[w - 1], Bk[w - 1])
    for j in range(w - 2, -1, -1):
        u = bd.add(XOR, A[j], gt); v = bd.add(AND, u, t[j]); gt = bd.add(XOR, v, gt)
    if variant == 0:
        p = [bd.add(AND, gt, t[j]) for j in range(w)]
        mn = [bd.add(XOR, A[j], p[j]) for j in range(w)]; mx = [bd.add(XOR, Bk[j], p[j]) for j in range(w)]
    else:  # mux: min = gt ? b : a ; max = gt ? a : b, 3 gates / output bit
        mn = []; mx = []
        for j in range(w):
            d = bd.add((0, 0, 1, 0), A[j], gt)   # a & ~gt
            e = bd.add(AND, Bk[j], gt)
            mn.append(bd.add(OR, d, e))
            d2 = bd.add(AND, A[j], gt); e2 = bd.add((0, 0, 1, 0), Bk[j], gt)
            mx.append(bd.add(OR, d2, e2))
    c = {'n': 2, 'w': w, 'gates': bd.g, 'outputs': mn + mx}
    if extra:
        rng = rng or random.Random(0)
        for _ in range(extra):
            a = rng.randrange(bd.V + len(bd.g)); b = rng.randrange(bd.V + len(bd.g))
            if a == b: continue
            bd.add(rng.choice([AND, OR, XOR, (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0), (1, 1, 1, 0)]), a, b)
        c['gates'] = bd.g
    return c

def prefix_sorter(w):
    """second natural construction: MSB-first 'prefix greater' scan, eq-so-far chain, then xor-swap"""
    bd = Bd(w); A = list(range(w)); Bk = [w + i for i in range(w)]
    t = [bd.add(XOR, A[j], Bk[j]) for j in range(w)]
    gt = bd.add((0, 0, 1, 0), A[0], Bk[0])
    eq = bd.add((1, 0, 0, 1), A[0], Bk[0])
    for j in range(1, w):
        d = bd.add((0, 0, 1, 0), A[j], Bk[j]); x = bd.add(AND, eq, d); gt = bd.add(OR, gt, x)
        if j < w - 1: eq = bd.add((0, 0, 1, 0), eq, t[j])
    p = [bd.add(AND, gt, t[j]) for j in range(w)]
    mn = [bd.add(XOR, A[j], p[j]) for j in range(w)]; mx = [bd.add(XOR, Bk[j], p[j]) for j in range(w)]
    return {'n': 2, 'w': w, 'gates': bd.g, 'outputs': mn + mx}
