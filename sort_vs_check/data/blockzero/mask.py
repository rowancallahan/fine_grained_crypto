"""Masked computation of the n thresholds of x: search for an SL family S over (x, y) that
contains thr_1..thr_n of x and loses fewer than 3n-3 classes under x := 0.

Variables: y_0..y_{ny-1} are the LOW variables, x_0..x_{n-1} the HIGH ones, so the
restriction x := 0 of a truth table is its lowest 2^ny bits.
"""
import random, sys, json

class Fam:
    def __init__(self, nx, ny):
        self.nx, self.ny = nx, ny
        self.V = nx + ny
        self.size = 1 << self.V
        self.full = (1 << self.size) - 1
        self.ysize = 1 << ny
        self.yfull = (1 << self.ysize) - 1
        self.var = []
        for i in range(self.V):
            t = 0
            blk = (1 << (1 << i)) - 1
            # pattern: 2^i zeros then 2^i ones, repeated
            period = 1 << (i + 1)
            unit = blk << (1 << i)
            reps = self.size // period
            # build by doubling
            t = unit
            w = period
            while w < self.size:
                t |= t << w
                w *= 2
            self.var.append(t)
        self.triv = set([0])
        for t in self.var:
            self.triv.add(self.norm(t))
        self.ytriv = set([0])
        for i in range(ny):
            self.ytriv.add(self.ynorm(self.var[i] & self.yfull))
        self.gates = []          # list of (table, a, b, kind) in order, new classes only
        self.cls = set()         # normed tables of non-trivial classes of S
        self.rcls = set()        # normed restricted classes (non-trivial) of S|x=0
        self.lost = []           # gates lost
        self.defs = {}           # table -> (op, a, b)
        self.order = []          # every defined table, in order

    def norm(self, t):
        return (t ^ self.full) if (t & 1) else t
    def ynorm(self, t):
        return (t ^ self.yfull) if (t & 1) else t
    def y(self, i): return self.var[i]
    def x(self, i): return self.var[self.ny + i]
    def is_wire(self, t):
        return t in (0, self.full) or t in self.var or t in self.defs

    def status(self, t):
        """'old' (trivial or class already present), 'surv', 'lost'"""
        n = self.norm(t)
        if n in self.triv or n in self.cls:
            return 'old'
        r = self.ynorm(t & self.yfull)
        if r in self.ytriv or r in self.rcls:
            return 'lost'
        return 'surv'

    def add(self, op, a, b, allow_lost=False):
        """op: 'and' with polarity bits, or 'xor'. Returns table or None if it would be lost."""
        assert self.wire_ok(a) and self.wire_ok(b), "inputs must be wires"
        if op == 'xor':
            t = a ^ b
        else:
            i, j = op
            t = (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
        st = self.status(t)
        if st == 'old':
            if t not in self.defs and t not in self.var and t not in (0, self.full):
                self.defs[t] = (op, a, b); self.order.append(t)
            return t
        if st == 'lost' and not allow_lost:
            return None
        self.defs[t] = (op, a, b); self.order.append(t)
        self.cls.add(self.norm(t))
        self.gates.append(t)
        if st == 'surv':
            self.rcls.add(self.ynorm(t & self.yfull))
        else:
            self.lost.append(t)
        return t

    def wire_ok(self, t):
        if t in (0, self.full) or t in self.var or t in self.defs:
            return True
        # complement of a wire is not literally a wire; we forbid it to stay honest
        return False

    def snapshot(self):
        return (list(self.gates), set(self.cls), set(self.rcls), list(self.lost), dict(self.defs), list(self.order))
    def restore(self, s):
        self.gates, self.cls, self.rcls, self.lost, self.defs, self.order = s[0], s[1], s[2], s[3], s[4], s[5]

class Masked:
    """true = W xor (xor of literals lits) xor c"""
    def __init__(self, W, lits, c, true):
        self.W, self.lits, self.c, self.true = W, tuple(lits), c, true

def check_masked(F, m):
    t = m.W
    for l in m.lits: t ^= F.y(l)
    if m.c: t ^= F.full
    assert t == m.true

def xor_chain(F, wires, rng, final_lost=False):
    """XOR all wires (list of tables) in some order such that every partial sum survives."""
    # cancel duplicates mod 2
    cnt = {}
    for w in wires: cnt[w] = cnt.get(w, 0) ^ 1
    ws = [w for w, c in cnt.items() if c and w != 0]
    const = 0
    if F.full in ws:
        ws.remove(F.full); const = 1
    if len(ws) == 1:
        return ws[0], const
    for attempt in range(200):
        snap = F.snapshot()
        rng.shuffle(ws)
        acc = ws[0]; ok = True
        for k, w in enumerate(ws[1:]):
            last = (k == len(ws) - 2)
            acc2 = F.add('xor', acc, w, allow_lost=(final_lost and last))
            if acc2 is None: ok = False; break
            acc = acc2
        if ok: return acc, const
        F.restore(snap)
    return None

def and_terms(F, P, Q, rng):
    """return (list of wires whose xor is P&Q xor const, const) creating one AND-type gate."""
    order = [(i, j) for i in (0, 1) for j in (0, 1)]
    rng.shuffle(order)
    for (i, j) in order:
        g = F.add((i, j), P, Q)
        if g is None: continue
        # (P^i)(Q^j) = PQ ^ jP ^ iQ ^ ij
        ws = [g]
        if j: ws.append(P)
        if i: ws.append(Q)
        return ws, (i & j)
    return None

def masked_and(F, v, w, fresh, rng, tries=300):
    """masked product of v and w with fresh mask literals `fresh` (list of y indices)."""
    for attempt in range(tries):
        snap = F.snapshot()
        res = _masked_and(F, v, w, fresh, rng)
        if res is not None:
            check_masked(F, res); return res
        F.restore(snap)
    return None

def _masked_and(F, v, w, fresh, rng):
    terms = []; const = 0
    def prod(P, Q):
        nonlocal const
        r = and_terms(F, P, Q, rng)
        if r is None: return False
        terms.extend(r[0]); const ^= r[1]; return True
    # vw = (Wv + Mv)(Ww + Mw)
    if not prod(v.W, w.W): return None
    for b in w.lits:
        if not prod(v.W, F.y(b)): return None
    if w.c: terms.append(v.W)
    for a in v.lits:
        if not prod(F.y(a), w.W): return None
    if v.c: terms.append(w.W)
    for a in v.lits:
        for b in w.lits:
            if a == b:
                terms.append(F.y(a))
            else:
                if not prod(F.y(a), F.y(b)): return None
    if w.c:
        for a in v.lits: terms.append(F.y(a))
    if v.c:
        for b in w.lits: terms.append(F.y(b))
    const ^= (v.c & w.c)
    for l in fresh: terms.append(F.y(l))
    r = xor_chain(F, terms, rng)
    if r is None: return None
    R, c2 = r
    const ^= c2
    return Masked(R, fresh, const, v.true & w.true)

def neg(F, m):
    return Masked(m.W, m.lits, m.c ^ 1, m.true ^ F.full)

def unmask(F, m, s, s2, rng, tries=300):
    """m is masked T with T(x=0)=0. Build U = T or (s & s2), V = T or (~s & s2), then T = U & V."""
    T = m.true
    for attempt in range(tries):
        snap = F.snapshot()
        ok = True
        outs = []
        for pol in (0, 1):
            terms = [m.W] + [F.y(l) for l in m.lits]
            const = m.c
            # (not T) * sel * s2,  not T = W + lits + c + 1
            sel = (pol, 0)   # (s^pol) & X
            def pub(X):
                g = F.add((pol, 0), F.y(s), X)       # (s^pol) & X
                if g is None: return None
                return F.add((0, 0), g, F.y(s2))
            e = pub(m.W)
            if e is None: ok = False; break
            terms.append(e)
            lits = list(m.lits)
            cc = m.c ^ 1
            # constant folded into first literal: ((l ^ cc) & sel) & s2
            first = True
            for l in lits:
                if first and cc:
                    g = F.add((pol, 1), F.y(s), F.y(l))
                    first = False
                else:
                    g = F.add((pol, 0), F.y(s), F.y(l))
                    first = False
                if g is None: ok = False; break
                g2 = F.add((0, 0), g, F.y(s2))
                if g2 is None: ok = False; break
                terms.append(g2)
            if not ok: break
            r = xor_chain(F, terms, rng)
            if r is None: ok = False; break
            U, c2 = r
            const ^= c2
            want = T | ((F.y(s) ^ (F.full if pol else 0)) & F.y(s2))
            if const:
                # U is the complement of what we want; fine for an AND-type final gate
                assert U ^ F.full == want
            else:
                assert U == want
            outs.append((U, const))
        if ok:
            (U, cu), (Vv, cv) = outs
            Tt = F.add((cu, cv), U, Vv, allow_lost=True)
            assert Tt == T, "final gate wrong"
            return Tt
        F.restore(snap)
    return None

def build(n, ny, seed, verbose=False):
    rng = random.Random(seed)
    F = Fam(n, ny)
    free = list(range(ny))
    first = [0]
    def fresh(k):
        if first[0] < n:
            first[0] += 1
            return [first[0] - 1]
        return rng.sample(range(ny), k)
    # level-1 masked wires
    vals = []
    for i in range(n):
        l = fresh(1)
        G = F.add('xor', F.x(i), F.y(l[0]), allow_lost=True)
        vals.append(Masked(G, l, 0, F.x(i)))
    # thresholds via the "insertion" recurrence on true values:
    # t[k] after adding x_i:  t'[k] = t[k] or (x_i and t[k-1])
    # we use a sorting network of comparators (and/or) for small n
    nets = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)],
            5: [(0, 1), (3, 4), (2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (1, 3), (1, 2)]}
    net = nets[n]
    # which comparator outputs are final?  (last time a line is touched)
    lastuse = {}
    for idx, (a, b) in enumerate(net):
        lastuse[a] = idx; lastuse[b] = idx
    finals = {}
    for idx, (a, b) in enumerate(net):
        va, vb = vals[a], vals[b]
        for line, isand in ((a, True), (b, False)):
            m = None
            for rep in range(40):
                fr = fresh(2)
                if isand:
                    m = masked_and(F, va, vb, fr, rng, tries=20)
                else:
                    m = masked_and(F, neg(F, va), neg(F, vb), fr, rng, tries=20)
                    if m is not None: m = neg(F, m)
                if m is not None: break
            if m is None: return None, "masked gate failed at comparator %d" % idx
            check_masked(F, m)
            if lastuse[line] == idx:
                finals[line] = m
            newv = m
            if isand: na = newv
            else: nb = newv
        vals[a], vals[b] = na, nb
    # unmask: line 0 holds AND (thr n), line n-1 holds OR (thr 1): line i = thr_{n-i}
    for line in range(n):
        m = finals[line]
        T = None
        for rep in range(60):
            fr = fresh(2)
            T = unmask(F, m, fr[0], fr[1], rng, tries=10)
            if T is not None: break
        if T is None: return None, "unmask failed line %d" % line
    return F, "ok"

def thr_table(F, k):
    t = 0
    for a in range(F.size):
        xs = a >> F.ny
        if bin(xs).count('1') >= k: t |= 1 << a
    return t

def verify(F):
    """independent recount of N(S), N(S|x=0) from the gate list + SL check"""
    S = list(F.order)
    wires = set([0, F.full] + F.var)
    for t in S:
        op, a, b = F.defs[t]
        assert a in wires and b in wires, "not straight-line"
        if op == 'xor': tt = a ^ b
        else: tt = (a ^ (F.full if op[0] else 0)) & (b ^ (F.full if op[1] else 0))
        assert tt == t
        wires.add(t)
    cls = set(F.norm(t) for t in S) - F.triv
    r = set(F.ynorm(t & F.yfull) for t in S) - F.ytriv
    for k in range(1, F.nx + 1):
        assert thr_table(F, k) in wires, "threshold %d missing" % k
    return len(S), len(cls), len(r)

if __name__ == '__main__':
    n = int(sys.argv[1]); ny = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    F, msg = build(n, ny, seed)
    print(msg)
    if F:
        g, N, N0 = verify(F)
        print("n=%d ny=%d gates=%d N(S)=%d N(S|x=0)=%d loss=%d  (3n-3=%d)" % (n, ny, g, N, N0, N - N0, 3 * n - 3))
        print("lost gates:", len(F.lost))
        # dump: wires numbered: 0 = const false, 1..ny = y, ny+1..ny+nx = x, then gates
        idx = {0: 0}
        for i, t in enumerate(F.var): idx[t] = i + 1
        out = []
        for t in F.order:
            op, a, b = F.defs[t]
            assert a != F.full and b != F.full
            out.append(['xor' if op == 'xor' else 'and%d%d' % op, idx[a], idx[b]])
            idx[t] = len(idx)
        json.dump({'nx': n, 'ny': ny, 'gates': out}, open('fam_%d_%d_%d.json' % (n, ny, seed), 'w'))
