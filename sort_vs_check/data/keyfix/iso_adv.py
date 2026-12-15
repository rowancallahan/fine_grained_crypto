"""ISO_ADV: masked sorter family built against ALL 2n isolation restrictions iota_{k,c} at once.
Layout (blockzero convention): low vars y_{i*(w-1)+j} = bit j+1 of key i; high vars x_i = top bit of key i.
A restriction = a block index p (bit i of p = value of x_i):  iota_{k,0}: p = all-ones minus bit k;  iota_{k,1}: p = 1<<k.
FamK: a gate is 'lost' if its restricted class is trivial/duplicate under ANY of the 2n restrictions.  Builder = blockzero/sorter.py
masked arithmetic with strict survival on all restrictions; explicit lost gates only: x_i^y (n), top outputs, pass-through outputs.
usage: python3 iso_adv.py n w seed0 seed1 [secs] [outprefix]"""
import sys, os, random, json, time
D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(D, '..', 'blockzero')); sys.path.insert(0, D)
from mask import Fam, xor_chain
import sorter as SO
from sorter import M, mand, mxor, reveal, neg, NETS, pool_pick, sorter_tables
NETS = dict(NETS)
NETS[5] = [(0, 1), (3, 4), (2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (1, 3), (1, 2)]

def patterns(n):
    full = (1 << n) - 1
    return [(k, c, (full ^ (1 << k)) if c == 0 else (1 << k)) for k in range(n) for c in (0, 1)]

class FamK(Fam):
    def __init__(self, nx, ny, P):
        super().__init__(nx, ny)
        self.P = list(P); self.rc = [set() for _ in P]; self.slack = 0
    def blk(self, t, p): return self.ynorm((t >> (p * self.ysize)) & self.yfull)
    def flags(self, t):
        return [(b in self.ytriv or b in self.rc[i]) for i, b in ((i, self.blk(t, p)) for i, p in enumerate(self.P))]
    def status(self, t):
        n = self.norm(t)
        if n in self.triv or n in self.cls: return 'old'
        return 'lost' if any(self.flags(t)) else 'surv'
    def add(self, op, a, b, allow_lost=False):
        assert self.wire_ok(a) and self.wire_ok(b)
        if op == 'xor': t = a ^ b
        else:
            i, j = op[0], op[1]
            t = (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
            if len(op) == 3 and op[2]: t ^= self.full
        st = self.status(t)
        if st == 'old':
            if t not in self.defs and t not in self.var and t not in (0, self.full):
                self.defs[t] = (op, a, b); self.order.append(t)
            return t
        if st == 'lost' and not allow_lost:
            if self.slack <= 0: return None
            self.slack -= 1
        self.defs[t] = (op, a, b); self.order.append(t)
        self.cls.add(self.norm(t)); self.gates.append(t)
        if st == 'lost': self.lost.append(t)
        for i, p in enumerate(self.P):
            b_ = self.blk(t, p)
            if b_ not in self.ytriv: self.rc[i].add(b_)
        return t
    def snapshot(self): return super().snapshot() + ([set(s) for s in self.rc], self.slack)
    def restore(self, s): super().restore(s); self.rc = [set(x) for x in s[6]]; self.slack = s[7]

def unmask_top(F, m, rng, reps=3000, final_not=0):
    """m masks T with T|p = 0 for all p: U = T or (q1&q2), V = T or (~q1&q2), T = U & V (one lost gate)."""
    T = m.true
    for rep in range(reps):
        snap = F.snapshot()
        q1 = pool_pick(F, rng, 1)[0]
        pure = [t for t in F.order + F.var[:F.ny] if all(((t >> (k * F.ysize)) & F.yfull) == (t & F.yfull) for k in range(1, F.size // F.ysize))]
        q2 = rng.choice(pure)
        bad = False
        for pol in (0, 1):
            pi = (q1 ^ (F.full if pol else 0)) & q2
            if F.status(pi) != 'surv': bad = True
        if bad or F.ynorm((q1 & q2) & F.yfull) == F.ynorm(((q1 ^ F.full) & q2) & F.yfull):
            F.restore(snap); continue
        ok = True; outs = []
        for pol in (0, 1):
            terms = [m.W] + list(m.lits); const = m.c
            cc = m.c ^ 1; first = True
            for X in [m.W] + list(m.lits):
                if X is m.W or X == m.W: jj = 0
                elif first and cc: jj = 1; first = False
                else: jj = 0; first = False
                if rng.random() < 0.5:
                    g = F.add((pol, jj), q1, X)
                    if g is None: ok = False; break
                    g2 = F.add((0, 0), g, q2)
                else:
                    g = F.add((0, jj), q2, X)
                    if g is None: ok = False; break
                    g2 = F.add((0, pol), g, q1)
                if g2 is None: ok = False; break
                terms.append(g2)
            if not ok: break
            if cc and first: ok = False; break
            r = xor_chain(F, terms, rng)
            if r is None: ok = False; break
            U, c2 = r; const ^= c2
            want = T | ((q1 ^ (F.full if pol else 0)) & q2)
            if (U ^ (F.full if const else 0)) != want: ok = False; break
            outs.append((U, const))
        if ok:
            (U, cu), (Vv, cv) = outs
            Tt = F.add((cu, cv, final_not), U, Vv, allow_lost=True)
            assert Tt == (T ^ F.full if final_not else T)
            return Tt
        F.restore(snap)
    raise RuntimeError("unmask_top failed")

def unmask_mid(F, m, rng, reps=200):
    """T constant on every restriction but with both constants occurring: T = (W^lits-l) ^ l, two lost gates (U trivial, T)."""
    for rep in range(reps):
        snap = F.snapshot()
        lits = list(m.lits); rng.shuffle(lits)
        l = lits[-1]; rest = [m.W] + lits[:-1]
        r = xor_chain(F, rest, rng, final_lost=True)
        if r is None: F.restore(snap); continue
        U, c2 = r
        c = m.c ^ c2
        if c: U = F.add((1, 1), U, 0, allow_lost=True)
        T = F.add('xor', U, l, allow_lost=True)
        if T == m.true: return T
        F.restore(snap)
    raise RuntimeError("unmask_mid failed")

def build(n, w, seed, net=None, nmask=2, slack=0):
    rng = random.Random(seed)
    ny = n * (w - 1)
    P = [p for _, _, p in patterns(n)]
    F = FamK(n, ny, P)
    F.slack = slack
    SO_F = F
    K = []
    import itertools
    pairs = list(itertools.combinations(range(ny), nmask)); rng.shuffle(pairs)
    for i in range(n):
        ls = list(pairs[i % len(pairs)]) if nmask == 2 else rng.sample(range(ny), nmask)
        G = F.add('xor', F.x(i), F.y(ls[0]), allow_lost=True)
        r = G
        for l in ls[1:]:
            r2 = F.add('xor', r, F.y(l)); assert r2 is not None; r = r2
        bits = [M(r, [F.y(l) for l in ls], 0, F.x(i))]
        for j in range(w - 1):
            t = F.y(i * (w - 1) + j); bits.append(M(t, [], 0, t))
        K.append(bits)
    tabs = sorter_tables(F, n, w)
    reserved = [set() for _ in P]
    for ip, p in enumerate(P):
        for i in range(n):
            for j in range(w):
                r = F.blk(tabs[i * w + j], p)
                if r not in F.ytriv and r not in F.rc[ip]: reserved[ip].add(r)
    for ip in range(len(P)): F.rc[ip] |= reserved[ip]
    for (a, b) in (net or NETS[n]):
        A, Bk = K[a], K[b]
        g = None; ts = [None] * w
        for j in range(w - 1, -1, -1):
            ts[j] = mxor(F, A[j], Bk[j], rng)
            h = mand(F, A[j], neg(F, Bk[j]), rng)
            g = h if g is None else mxor(F, h, mand(F, neg(F, ts[j]), g, rng), rng)
        mn = []; mx = []
        for j in range(w):
            pp = mand(F, g, ts[j], rng)
            mx.append(mxor(F, Bk[j], pp, rng)); mn.append(mxor(F, A[j], pp, rng))
        K[a], K[b] = mn, mx
    for ip in range(len(P)): F.rc[ip] -= reserved[ip]
    outs = []
    for i in range(n):
        m = K[i][0]
        if i == 0: outs.append(unmask_top(F, m, rng))
        elif i == n - 1: outs.append(unmask_top(F, neg(F, m), rng, final_not=1))
        else: outs.append(unmask_mid(F, m, rng))
        for j in range(1, w):
            m = K[i][j]
            if not m.lits and m.W in F.var: outs.append(m.W); continue
            outs.append(reveal(F, m, rng, lost_ok=(i in (0, n - 1))))
    assert outs == tabs, "not a sorter"
    return F, outs

def to_circuit(F, outs, n, w):
    """keyfix format. y_{i*(w-1)+j} -> var i*w+1+j ; x_i -> var i*w."""
    ny = n * (w - 1); V = n * w
    idx = {0: -1}
    for v in range(ny):
        i, j = divmod(v, w - 1); idx[F.var[v]] = i * w + 1 + j
    for i in range(n): idx[F.var[ny + i]] = i * w
    gates = []
    if any(F.full in (F.defs[t][1], F.defs[t][2]) for t in F.order) or F.full in outs:
        gates.append(((1, 1, 1, 1), -1, -1)); idx[F.full] = V
    for t in F.order:
        op, a, b = F.defs[t]
        if op == 'xor': op4 = (0, 1, 1, 0)
        else:
            i, j = op[0], op[1]; o = op[2] if len(op) == 3 else 0
            op4 = tuple(int(((p ^ i) & (q ^ j)) ^ o) for p in (0, 1) for q in (0, 1))
        gates.append((op4, idx[a], idx[b])); idx[t] = V + len(gates) - 1
    return {'n': n, 'w': w, 'gates': [[list(g[0]), g[1], g[2]] for g in gates], 'outputs': [idx[o] for o in outs]}

def evaluate(c, greedy=False):
    from isolation import run
    from verify_sl import checks
    import tempfile
    p = tempfile.mktemp(suffix='.json', dir='/tmp'); json.dump(c, open(p, 'w'))
    try: return run(p, greedy)
    finally: os.remove(p)

if __name__ == '__main__':
    n, w, s0, s1 = map(int, sys.argv[1:5]); tmax = float(sys.argv[5]) if len(sys.argv) > 5 else 120
    pref = sys.argv[6] if len(sys.argv) > 6 else 'isoadv'
    t0 = time.time(); nb = nf = 0; best = None
    for seed in range(s0, s1):
        if time.time() - t0 > tmax: break
        try: F, outs = build(n, w, seed)
        except (RuntimeError, AssertionError, KeyError, IndexError) as e: nf += 1; continue
        nb += 1
        c = to_circuit(F, outs, n, w)
        try: _, _, N, rows = evaluate(c)
        except AssertionError as e: print(seed, 'verify fail', e, flush=True); continue
        ks = [r['kill'] for r in rows.values()]; ds = [r['kdce'] for r in rows.values()]
        print(f"seed={seed} N={N} kill max/min={max(ks)}/{min(ks)} kdce max/min={max(ds)}/{min(ds)}  targets 4w-2={4*w-2} 4w+4n-10={4*w+4*n-10}", flush=True)
        if best is None or (max(ks), max(ds)) < best[0]:
            best = ((max(ks), max(ds)), seed); json.dump(c, open(f'{pref}_{n}_{w}_best.json', 'w'))
    print('built', nb, 'failed', nf, 'best', best)
