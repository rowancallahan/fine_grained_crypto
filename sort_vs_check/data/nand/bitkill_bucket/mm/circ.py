"""B2 circuits: representation, bit-parallel simulation, simplification, verification.

Format (same as data/search/constructed.jsonl): wires 0..N-1 are inputs (input bit p = position
p = i*w + j, j = 0 MSB); gate g is wire N+g and is [a, b, tt] with tt[2*va + vb] its value.
"""
import random

FULL_LIMIT = 16   # exhaustive truth tables up to this many inputs


class Circ:
    def __init__(self, N, gates=None, outputs=None):
        self.N, self.gates, self.outputs = N, list(gates or []), list(outputs or [])

    def gate(self, a, b, tt):
        assert 0 <= a < self.N + len(self.gates) and 0 <= b < self.N + len(self.gates)
        self.gates.append([a, b, list(tt)])
        return self.N + len(self.gates) - 1

    # common gates
    def AND(s, a, b): return s.gate(a, b, [0, 0, 0, 1])
    def OR(s, a, b): return s.gate(a, b, [0, 1, 1, 1])
    def XOR(s, a, b): return s.gate(a, b, [0, 1, 1, 0])
    def XNOR(s, a, b): return s.gate(a, b, [1, 0, 0, 1])
    def ANDN(s, a, b): return s.gate(a, b, [0, 0, 1, 0])   # a & !b
    def LE(s, a, b): return s.gate(a, b, [1, 1, 0, 1])     # !a | b
    def NOT(s, a): return s.gate(a, a, [1, 1, 0, 0])
    def CONST(s, v): return s.gate(0, 0, [v, v, v, v])

    @property
    def size(self): return len(self.gates)

    def to_json(self, kind, n, w):
        return {'kind': kind, 'n': n, 'w': w, 'size': self.size,
                'gates': [list(g) for g in self.gates], 'outputs': list(self.outputs)}

    @staticmethod
    def from_json(d):
        return Circ(d['n'] * d['w'], d['gates'], d['outputs'])


def apply_tt(tt, x, y, mask):
    r = 0
    if tt[0]: r |= ~x & ~y
    if tt[1]: r |= ~x & y
    if tt[2]: r |= x & ~y
    if tt[3]: r |= x & y
    return r & mask


def input_patterns(N, rows):
    """bit-parallel input words for a list of input integers"""
    words = [0] * N
    for r, x in enumerate(rows):
        for p in range(N):
            if (x >> p) & 1:
                words[p] |= 1 << r
    return words


def full_inputs(N):
    R = 1 << N
    words = []
    for p in range(N):
        blk = (1 << (1 << p)) - 1        # 2^p ones
        period = 1 << (p + 1)
        w = 0
        unit = blk << (1 << p)           # zeros then ones within one period
        for s in range(0, R, period):
            w |= unit << s
        words.append(w)
    return words, (1 << R) - 1


def simulate(c, words, mask):
    v = list(words)
    for a, b, tt in c.gates:
        v.append(apply_tt(tt, v[a], v[b], mask))
    return v


def tables(c):
    """all wire truth tables (exhaustive), N <= FULL_LIMIT"""
    assert c.N <= FULL_LIMIT
    words, mask = full_inputs(c.N)
    return simulate(c, words, mask), mask


# ---------------------------------------------------------------- references
def keyvals(x, n, w):
    ks = []
    for i in range(n):
        v = 0
        for j in range(w):
            v = 2 * v + ((x >> (i * w + j)) & 1)
        ks.append(v)
    return ks


def ref_out(kind, n, w, x):
    ks = keyvals(x, n, w)
    if kind == 'check':
        return [int(ks == sorted(ks))]
    s = sorted(ks)
    return [(s[i] >> (w - 1 - j)) & 1 for i in range(n) for j in range(w)]


def target_tables(kind, n, w):
    N = n * w
    R = 1 << N
    m = 1 if kind == 'check' else N
    T = [0] * m
    for x in range(R):
        o = ref_out(kind, n, w, x)
        for h in range(m):
            if o[h]:
                T[h] |= 1 << x
    return T


def test_rows(n, w, count=3000, seed=1):
    N = n * w
    rng = random.Random(seed)
    rows = [rng.getrandbits(N) for _ in range(count)]
    # structured: sorted / reverse / many duplicates
    for _ in range(count // 3):
        ks = [rng.getrandbits(w) for _ in range(n)]
        for mode in range(3):
            kk = sorted(ks) if mode == 0 else sorted(ks, reverse=True) if mode == 1 else \
                [ks[rng.randrange(2)] for _ in range(n)]
            x = 0
            for i, k in enumerate(kk):
                for j in range(w):
                    if (k >> (w - 1 - j)) & 1:
                        x |= 1 << (i * w + j)
            rows.append(x)
    return rows


def verify(c, kind, n, w):
    """exhaustive if N <= FULL_LIMIT, else random+structured testing. Returns 'exhaustive' or 'random'."""
    N = n * w
    assert c.N == N
    if N <= FULL_LIMIT:
        v, mask = tables(c)
        T = target_tables(kind, n, w)
        assert len(c.outputs) == len(T)
        for h, o in enumerate(c.outputs):
            assert v[o] == T[h], ('output', h)
        return 'exhaustive'
    rows = test_rows(n, w)
    words = input_patterns(N, rows)
    mask = (1 << len(rows)) - 1
    v = simulate(c, words, mask)
    for r, x in enumerate(rows):
        exp = ref_out(kind, n, w, x)
        got = [(v[o] >> r) & 1 for o in c.outputs]
        assert got == exp, (x, got, exp)
    return 'random'


# ---------------------------------------------------------------- simplifier
def simplify(c, use_functions=None):
    """Constant propagation, merging of wires with equal or complementary functions
    (by exhaustive truth table if N <= FULL_LIMIT, else structural hashing only),
    absorption of negations into consumers, dead-gate removal.  Function-preserving."""
    N = c.N
    if use_functions is None:
        use_functions = N <= FULL_LIMIT
    if use_functions:
        words, mask = full_inputs(N)
    # every old wire maps to a 'ref': ('c', bit) | ('w', newwire, neg)
    out = Circ(N)
    ref = [('w', p, 0) for p in range(N)]
    fn = {}            # new wire -> truth table
    canon = {}         # canonical truth table (value 0 at row 0) -> (new wire, neg relative)
    shash = {}         # (a, b, tt) -> new wire
    if use_functions:
        for p in range(N):
            fn[p] = words[p]
            canon.setdefault(words[p], (p, 0))
    for a, b, tt in c.gates:
        ra, rb = ref[a], ref[b]
        # reduce to a function of base wires
        def lit(r):
            return r
        # evaluate gate on constant/neg-folded inputs
        def val_at(xa, xb):
            return tt[2 * xa + xb]
        if ra[0] == 'c' and rb[0] == 'c':
            ref.append(('c', val_at(ra[1], rb[1]))); continue
        if ra[0] == 'c' or rb[0] == 'c':
            if ra[0] == 'c':
                f = [val_at(ra[1], rb[2] ^ y) for y in (0, 1)]
                base = rb[1]
            else:
                f = [val_at(ra[2] ^ y, rb[1]) for y in (0, 1)]
                base = ra[1]
            if f[0] == f[1]:
                ref.append(('c', f[0]))
            else:
                ref.append(('w', base, f[0]))
            continue
        # both wires: fold negations into the table
        na, nb = ra[2], rb[2]
        wa, wb = ra[1], rb[1]
        t = [tt[2 * (x ^ na) + (y ^ nb)] for x in (0, 1) for y in (0, 1)]
        if wa == wb:
            f = [t[0], t[3]]
            if f[0] == f[1]: ref.append(('c', f[0]))
            else: ref.append(('w', wa, f[0]))
            continue
        if wa > wb:
            wa, wb = wb, wa
            t = [t[0], t[2], t[1], t[3]]
        if t[0] == t[1] and t[2] == t[3]:       # depends on a only
            ref.append(('w', wa, t[0])) if t[0] != t[2] else ref.append(('c', t[0])); continue
        if t[0] == t[2] and t[1] == t[3]:       # depends on b only
            ref.append(('w', wb, t[0])); continue
        neg = t[0]                              # normalise: value 0 at (0,0)
        tn = [x ^ neg for x in t]
        key = (wa, wb, tuple(tn))
        if key in shash:
            ref.append(('w', shash[key], neg)); continue
        if use_functions:
            f = apply_tt(tn, fn[wa], fn[wb], mask)
            cf, cneg = (f, 0) if not (f & 1) else (f ^ mask, 1)
            if cf == 0:
                ref.append(('c', cneg ^ neg)); continue
            if cf in canon:
                w0, n0 = canon[cf]
                ref.append(('w', w0, n0 ^ cneg ^ neg)); continue
        g = out.gate(wa, wb, tn)
        shash[key] = g
        if use_functions:
            fn[g] = f
            canon[cf] = (g, cneg)
        ref.append(('w', g, neg))
    # a gate whose every output use is negated is complemented in place (consumers absorb it)
    pol = {}
    for o in c.outputs:
        r = ref[o]
        if r[0] == 'w' and r[1] >= N:
            pol.setdefault(r[1], set()).add(r[2])
    flip = {g for g, ps in pol.items() if ps == {1}}
    for gi, g2 in enumerate(out.gates):
        x, y = int(g2[0] in flip), int(g2[1] in flip)
        g2[2] = [g2[2][2 * (u ^ x) + (v ^ y)] ^ int(N + gi in flip) for u in (0, 1) for v in (0, 1)]
    ref = [(r[0], r[1], r[2] ^ int(r[1] in flip)) if r[0] == 'w' else r for r in ref]
    # outputs: negated or constant outputs need one gate each (shared)
    extra = {}
    outs = []
    for o in c.outputs:
        r = ref[o]
        if r[0] == 'c':
            k = ('c', r[1])
            if k not in extra: extra[k] = out.CONST(r[1])
            outs.append(extra[k])
        elif r[2]:
            k = ('n', r[1])
            if k not in extra: extra[k] = out.NOT(r[1])
            outs.append(extra[k])
        else:
            outs.append(r[1])
    out.outputs = outs
    return absorb_not(dead(out))


def absorb_not(c):
    """a NOT gate that feeds only gates (no output) can be folded into its consumers"""
    changed = True
    while changed:
        changed = False
        outs = set(c.outputs)
        for gi, (a, b, tt) in enumerate(c.gates):
            w = c.N + gi
            if a == b and tt[0] == 1 and tt[3] == 0 and w not in outs:
                # fold into consumers
                for g2 in c.gates:
                    if g2[0] == w or g2[1] == w:
                        x = g2[0] == w
                        y = g2[1] == w
                        a2 = a if x else g2[0]
                        b2 = a if y else g2[1]
                        t2 = [g2[2][2 * (u ^ x) + (v ^ y)] for u in (0, 1) for v in (0, 1)]
                        g2[0], g2[1], g2[2] = a2, b2, t2
                changed = True
                break
        if changed:
            c = dead(c)
    return c


def dead(c):
    N = c.N
    live = set(c.outputs)
    for gi in range(len(c.gates) - 1, -1, -1):
        if N + gi in live:
            a, b, _ = c.gates[gi]
            live.add(a); live.add(b)
    new = {p: p for p in range(N)}
    out = Circ(N)
    for gi, (a, b, tt) in enumerate(c.gates):
        if N + gi in live:
            new[N + gi] = out.gate(new[a], new[b], tt)
    out.outputs = [new[o] for o in c.outputs]
    return out
