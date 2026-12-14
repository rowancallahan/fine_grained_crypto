"""Multi-item adversary: random masked-sorter builder for n=2 where a gate is rejected if it is 'lost' (restricted image trivial / already
present) under ANY menu item, except for gates added with allow_lost, which are accepted while every item's lost-count stays <= BUDGET.
Reuses the masked arithmetic (M, mand, mxor, reveal) of blockzero/sorter.py through a Fam-compatible class."""
import sys, os, random, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sorter as S
from mask import xor_chain
import tk, kf

class MFam:
    def __init__(self, w, items, budget):
        self.w = w; self.V = 2 * w; self.size = 1 << self.V; self.ny = self.V
        self.full = (1 << self.size) - 1; self.budget = budget
        self.var = []
        for v in range(self.V):
            t = 0
            for a in range(self.size):
                if (a >> v) & 1: t |= 1 << a
            self.var.append(t)
        self.items = items; self.rest = []; self.permissive = False
        for it in items:
            rho = it['rho']; surv = [v for v in range(self.V) if v not in rho]; m = len(surv)
            idx = []
            for r in range(1 << m):
                val = {v: (r >> k) & 1 for k, v in enumerate(surv)}
                for v, s in rho.items(): val[v] = s[1] if s[0] == 'c' else val[s[1]] ^ s[2]
                idx.append(sum(val[v] << v for v in range(self.V)))
            self.rest.append((idx, (1 << (1 << m)) - 1))
        self.triv = {0}
        for t in self.var: self.triv.add(self.norm(t))
        self.rtriv = []
        for k, it in enumerate(items):
            s = {0}
            for t in self.var: s.add(self.rnorm(k, self.restr(k, t)))
            self.rtriv.append(s)
        self.cls = set(); self.rcls = [set() for _ in items]; self.lostc = [0] * len(items)
        self.defs = {}; self.order = []; self.gates = []; self.lost = []
    def norm(self, t): return (t ^ self.full) if (t & 1) else t
    def restr(self, k, t):
        idx = self.rest[k][0]; r = 0
        for i, p in enumerate(idx):
            if (t >> p) & 1: r |= 1 << i
        return r
    def rnorm(self, k, r): return (r ^ self.rest[k][1]) if (r & 1) else r
    def y(self, i): return self.var[i]
    def wire_ok(self, t): return t in (0, self.full) or t in self.var or t in self.defs
    def images(self, t):
        return [self.rnorm(k, self.restr(k, t)) for k in range(len(self.items))]
    def add(self, op, a, b, allow_lost=False):
        if op == 'xor': t = a ^ b
        else:
            i, j = op; t = (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
        n = self.norm(t)
        if n in self.triv or n in self.cls:
            if t not in self.defs and t not in self.var and t not in (0, self.full):
                self.defs[t] = (op, a, b); self.order.append(t)
            return t
        im = self.images(t)
        lost = [k for k, r in enumerate(im) if r in self.rtriv[k] or r in self.rcls[k]]
        if lost:
            if not (allow_lost or self.permissive): return None
            if any(self.lostc[k] + 1 > self.budget for k in lost): return None
        self.defs[t] = (op, a, b); self.order.append(t); self.cls.add(n); self.gates.append(t)
        for k, r in enumerate(im):
            if k in lost: self.lostc[k] += 1
            else: self.rcls[k].add(r)
        return t
    def snapshot(self):
        return (list(self.gates), set(self.cls), [set(s) for s in self.rcls], list(self.lostc), dict(self.defs), list(self.order))
    def restore(self, s):
        self.gates, self.cls, self.rcls, self.lostc, self.defs, self.order = list(s[0]), set(s[1]), [set(x) for x in s[2]], list(s[3]), dict(s[4]), list(s[5])

def sort_tables(F, w):
    tabs = [0] * (2 * w)
    for a in range(F.size):
        A = tuple((a >> j) & 1 for j in range(w)); B = tuple((a >> (w + j)) & 1 for j in range(w))
        mn, mx = (A, B) if A <= B else (B, A)
        for j in range(w):
            if mn[j]: tabs[j] |= 1 << a
            if mx[j]: tabs[w + j] |= 1 << a
    return tabs

def build(w, items, budget, seed, nmask=2, permissive=False, mask_mode='random'):
    rng = random.Random(seed)
    F = MFam(w, items, budget); F.permissive = permissive
    K = []
    for key in range(2):
        bits = []
        for j in range(w):
            v = key * w + j
            others = [u for u in range(2 * w) if u != v]
            ls = rng.sample(others, nmask)
            if mask_mode == 'chain':
                ls = [v + 1] if v + 1 < 2 * w else [v - 1]
            elif mask_mode == 'chain2':
                ls = [u for u in (v + 1, v + 2) if u < 2 * w] or [v - 1, v - 2]
            r = F.add('xor', F.var[v], F.var[ls[0]], allow_lost=True)
            if r is None: raise RuntimeError('mask0')
            for l in ls[1:]:
                r2 = F.add('xor', r, F.var[l], allow_lost=True)
                if r2 is None: raise RuntimeError('mask1')
                r = r2
            bits.append(S.M(r, [F.var[l] for l in ls], 0, F.var[v]))
        K.append(bits)
    A, B = K
    g = None; ts = [None] * w
    for j in range(w - 1, -1, -1):
        ts[j] = S.mxor(F, A[j], B[j], rng)
        h = S.mand(F, A[j], S.neg(F, B[j]), rng)
        g = h if g is None else S.mxor(F, h, S.mand(F, S.neg(F, ts[j]), g, rng), rng)
    mn = []; mx = []
    for j in range(w):
        p = S.mand(F, g, ts[j], rng)
        mx.append(S.mxor(F, B[j], p, rng)); mn.append(S.mxor(F, A[j], p, rng))
    outs = []
    for m in mn + mx:
        if not m.lits and m.W in F.var: outs.append(m.W); continue
        outs.append(S.reveal(F, m, rng, lost_ok=True))
    return F, outs

def to_circuit(F, outs, w):
    idx = {0: -1}
    for v in range(F.V): idx[F.var[v]] = v
    gates = []
    for t in F.order:
        op, a, b = F.defs[t]
        if op == 'xor': op4 = (0, 1, 1, 0)
        else:
            i, j = op; op4 = tuple(int((p ^ i) & (q ^ j)) for p in (0, 1) for q in (0, 1))
        gates.append((op4, idx[a], idx[b])); idx[t] = F.V + len(gates) - 1
    return {'n': 2, 'w': w, 'gates': gates, 'outputs': [idx[o] for o in outs]}

def evaluate_true(c, w):
    """true (independent) kills of every menu item. Uses tk (numpy) -- note tk var layout: kf.inputs, independent of MFam layout."""
    return None

PERM = os.environ.get('PERM') == '1'
if __name__ == '__main__':
    w = int(sys.argv[1]); budget = int(sys.argv[2]); s0, s1 = int(sys.argv[3]), int(sys.argv[4]); nmask = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    items = tk.menu(w)
    best = None; ok = 0; fail = 0
    for seed in range(s0, s1):
        try:
            F, outs = build(w, items, budget, seed, nmask, PERM)
        except (RuntimeError, AssertionError, IndexError) as e:
            fail += 1; continue
        assert outs == sort_tables(F, w), 'not a sorter'
        # MFam layout differs from kf layout (var v = bit v of index vs bit V-1-v): convert circuit and recompute independently
        c = to_circuit(F, outs, w)
        cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
        res = tk.run_menu(c, items, cols)
        mx = max(k for n, k, v in res); ok += 1
        nbad = sum(1 for n, k, v in res if not (v[0] and v[1]))
        if best is None or mx < best[0]:
            best = (mx, seed, len(c['gates']), tk.N_of(cols, 2 * w), max(F.lostc), [n for n, k, v in res if k == mx])
            json.dump(c, open(os.path.join(HERE, f'adv_w{w}_b{budget}_m{nmask}.json'), 'w'))
            print('best so far', best, 'verify-bad', nbad, flush=True)
    print('done built', ok, 'failed', fail, 'best', best)
