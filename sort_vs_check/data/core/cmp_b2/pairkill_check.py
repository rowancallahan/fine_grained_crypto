"""Independent check of PairKillOpen (SortVsCheck/CmpB2Slope3.lean) against the padded family.

Method: semantic, not symbolic.  Every wire is a bitset of K random assignments (sample 0 is the
all-zero assignment, used for complement normalisation exactly like Lean `norm`).  Two wires are the
same function iff (w.h.p.) their bitsets agree (K=1024, collision prob ~ 2^-1000 per pair).
  Part A: padded family (3-share encoding of 5 inputs + pad-masked summands), N before / after
          every restriction of two input variables, and eligibility (restricted F is `Ch 4 _ 4 0`).
  Part B: exhaustive 3-variable pure pair chains: minimal SL families (N = 4) satisfy the
          image-form of PairKillOpen (so padding, not the statement's content, is the issue).
  Part C: the 65 optimal 5-gate B2 circuits of LE_2 (data/core/cmp_b2/opt_w2c.txt).
"""
import random, re, itertools, sys, os
random.seed(12345)
K = 1024
ALL = (1 << K) - 1

# ---------------------------------------------------------------- Part A
def build():
    """Return (nvars, gates, outwire, inputs).  wires: ints; vars are 0..nv-1, gates numbered after."""
    nv = 0
    def newvar():
        nonlocal nv; nv += 1; return nv - 1
    x = [newvar() for _ in range(5)]
    z = [newvar() for _ in range(5)]
    r = [newvar() for _ in range(5)]
    gates = []          # (op, u, v) ; wire id = nv_total + index -> we use ('g', k) symbolic
    cache = {}
    def g(op, u, v):
        key = (op, u, v)
        if key in cache: return cache[key]
        gates.append((op, u, v)); cache[key] = ('g', len(gates) - 1); return cache[key]
    sh = []
    for i in range(5):
        X = g('x', ('v', x[i]), ('v', z[i]))
        Y = g('x', X, ('v', r[i]))
        sh.append([Y, ('v', r[i]), ('v', z[i])])
    terms = [(0, 1)] + [(o, p, q) for o in (0, 1) for p, q in ((2, 3), (2, 4), (3, 4))]
    prods = []
    for t in terms:
        for ch in itertools.product(*[sh[i] for i in t]):
            cur = ch[0]
            for s in ch[1:]:
                cur = g('a', cur, s)
            prods.append(cur)
    L = len(prods)
    pads = [newvar() for _ in range(L)]
    B = [g('x', prods[j], ('v', pads[j])) for j in range(L)]
    P = B[0]
    for j in range(1, L): P = g('x', P, B[j])
    Q = P
    for j in range(L): Q = g('x', Q, ('v', pads[j]))
    return nv, gates, Q, x, L

def evaluate(nv, gates, fixed, sig):
    vs = []
    for i in range(nv):
        vs.append(((ALL if fixed[i] else 0) if i in fixed else sig[i]))
    out = []
    def val(w):
        return vs[w[1]] if w[0] == 'v' else out[w[1]]
    for op, u, v in gates:
        a, b = val(u), val(v)
        out.append(a ^ b if op == 'x' else a & b)
    return vs, out

def classes(vs, out, fixed):
    """N = number of distinct non-trivial complement classes among gate functions."""
    triv = {0, ALL}
    for i, s in enumerate(vs): triv.add(s); triv.add(s ^ ALL)
    cl = set()
    for s in out:
        n = s ^ ALL if s & 1 else s
        if n in triv or (n ^ ALL) in triv: continue
        cl.add(n)
    return len(cl)

def truth5(f5):  # f5: function of 5 bits -> tuple truth table
    return tuple(f5(b) for b in range(32))

def maj(a, b, c): return (a & b) | (a & c) | (b & c)

def is_ch4_n4(tt):
    """tt over 5 vars. Ch 4 g 4 0 <=> g = prl a b pa pb (literal c) with a,b,c distinct essential."""
    for a, b, c in itertools.permutations(range(5), 3):
        for pa, pb, pc in itertools.product((0, 1), repeat=3):
            ok = True
            for t in range(32):
                A = ((t >> a) & 1) ^ pa; Bv = ((t >> b) & 1) ^ pb; Cv = ((t >> c) & 1) ^ pc
                if tt[t] != (Cv if A == Bv else Bv): ok = False; break
            if ok: return True
    return False

def essential(tt):
    return [i for i in range(5) if any(tt[t] != tt[t ^ (1 << i)] for t in range(32))]

def partA():
    nv, gates, Q, x, L = build()
    print(f"[A] variables={nv} (5 inputs, 10 share pads, {L} summand pads), gates={len(gates)}, L={L}")
    sig = [random.getrandbits(K) & ~1 for _ in range(nv)]   # bit 0 = all-zero assignment
    vs, out = evaluate(nv, gates, {}, sig)
    # F wire check
    Fw = out[Q[1]]
    xs = [vs[i] for i in x]
    def mj(a, b, c): return (a & b) | (a & c) | (b & c)
    Fdirect = mj(xs[0], xs[1], mj(xs[2], xs[3], xs[4]))
    assert Fw == Fdirect, "output wire is not F"
    N0 = classes(vs, out, {})
    print(f"[A] N before = {N0}; output wire computes F = maj(x1,x2,maj(x3,x4,x5)) (checked on {K} samples)")
    Ftt = truth5(lambda t: maj(t & 1, (t >> 1) & 1, maj((t >> 2) & 1, (t >> 3) & 1, (t >> 4) & 1)))
    assert is_ch4_n4(Ftt) is False and len(essential(Ftt)) == 5
    # weight-8 chain check: F = prl x1 x2 (1,0) (prl x3 x4 (1,0) x5)
    for t in range(32):
        a, b, c, d, e = [(t >> i) & 1 for i in range(5)]
        T = e if (1 ^ c) == d else d
        assert Ftt[t] == (T if (1 ^ a) == b else b)
    print("[A] F = prl x1 x2 true false (prl x3 x4 true false x5)  (Ch 4 F 8 0 shape verified)")
    # all ordered pairs of input variables and constants
    elig = []; rows = []
    for a, b in itertools.permutations(range(5), 2):
        for al, be in itertools.product((0, 1), repeat=2):
            tt = list(Ftt)
            def restr(tt):
                r = []
                for t in range(32):
                    t2 = (t & ~(1 << a) & ~(1 << b)) | (al << a) | (be << b)
                    r.append(tt[t2])
                return tuple(r)
            rt = restr(tt)
            e_ok = is_ch4_n4(rt)
            vs2, out2 = evaluate(nv, gates, {x[a]: al, x[b]: be}, sig)
            N1 = classes(vs2, out2, {})
            rows.append((a, b, al, be, e_ok, N0 - N1))
            if e_ok: elig.append((a, b, al, be, N0 - N1))
    print(f"[A] eligible (a,b,alpha,beta) among input pairs: {len(elig)} of {len(rows)}; losses: "
          f"{sorted(set(l for *_, l in elig))}")
    print(f"[A] all input-pair restrictions: losses {sorted(set(r[-1] for r in rows))}")
    # single input and single aux restrictions are ineligible (F keeps >=4 essential vars / is unchanged)
    for a in range(5):
        for al in (0, 1):
            rt = tuple(Ftt[(t & ~(1 << a)) | (al << a)] for t in range(32))
            assert len(essential(rt)) >= 4
    assert all(l == 2 for *_, l in elig) and elig
    print("[A] every eligible restriction loses exactly 2 < 4  ==> padded family refutes PairKillOpen as stated")
    # fixings that involve an auxiliary variable: F restricted keeps >=4 essential variables
    # (one input fixed) or is unchanged (only aux fixed), so none is eligible.
    # sanity: aux-involving restrictions never lose 4 either (random sample)
    worst = 0
    for _ in range(40):
        a = random.randrange(nv); b = random.randrange(nv)
        if a == b: continue
        vs2, out2 = evaluate(nv, gates, {a: random.randrange(2), b: random.randrange(2)}, sig)
        worst = max(worst, N0 - classes(vs2, out2, {}))
    print(f"[A] random 40 arbitrary-variable pair fixings: max loss {worst} (not needed for eligibility)")
    return N0

# ---------------------------------------------------------------- Part B
def tt_ops():
    return list(range(16))
def apply_op(op, u, v, mask):
    # op bit (2*ui+vi) gives output for inputs (ui,vi); evaluate on bitsets
    r = 0
    for ui in (0, 1):
        for vi in (0, 1):
            if (op >> (2 * ui + vi)) & 1:
                r |= (u if ui else ~u & mask) & (v if vi else ~v & mask)
    return r

def partB():
    n = 3; NT = 1 << n; mask = (1 << NT) - 1
    var = [sum(1 << t for t in range(NT) if (t >> i) & 1) for i in range(n)]
    def nrm(f): return mask ^ f if f & 1 else f
    triv = set()
    for f in [0, mask] + var + [mask ^ v for v in var]: triv.add(f)
    def N(S): return len({nrm(f) for f in S if f not in triv})
    # all f = prl a b pa pb lit(c)
    fs = {}
    for a, b, c in itertools.permutations(range(n), 3):
        for pa, pb, pc in itertools.product((0, 1), repeat=3):
            f = 0
            for t in range(NT):
                A = ((t >> a) & 1) ^ pa; B_ = ((t >> b) & 1) ^ pb; C = ((t >> c) & 1) ^ pc
                if (C if A == B_ else B_): f |= 1 << t
            fs.setdefault(f, (a, b, pa, pb, c, pc))
    # enumerate SL families (as frozensets of functions) up to 6 gates, canonical by set
    start = frozenset()
    level = {start}
    fams = {0: level}
    allf = {}
    for size in range(1, 5):
        nxt = set()
        for S in fams[size - 1]:
            wires = [0, mask] + var + list(S)
            for u, v in itertools.combinations(wires, 2):
                for op in (0b1000, 0b0110):   # AND-type via complements below, XOR
                    pass
                for op in range(16):
                    g = apply_op(op, u, v, mask)
                    if g in triv or g in S: continue
                    nxt.add(S | {g})
        fams[size] = nxt
    res = {}
    for f, desc in fs.items():
        mins = None
        for size in range(1, 5):
            cand = [S for S in fams[size] if f in S and N(S) == size]
            if cand: mins = (size, cand); break
        res[f] = mins
    ok = True; nchk = 0
    for f, (a, b, pa, pb, c, pc) in fs.items():
        size, cand = res[f]
        # restricted-to-trivial pairs
        for S in cand:
            found = False
            for u, w in itertools.permutations(range(n), 2):
                for al, be in itertools.product((0, 1), repeat=2):
                    def fix(g):
                        r = 0
                        for t in range(NT):
                            t2 = (t & ~(1 << u) & ~(1 << w)) | (al << u) | (be << w)
                            if (g >> t2) & 1: r |= 1 << t
                        return r
                    f2 = fix(f)
                    if f2 not in triv: continue    # Ch 4 f' 0 0 means f' trivial
                    S2 = {fix(g) for g in S}
                    if N(S) - N(S2) >= 4: found = True
            nchk += 1
            ok &= found
    sizes = sorted({res[f][0] for f in fs})
    print(f"[B] 3-var pure pair chains: {len(fs)} functions, min B2 size(s) {sizes}; "
          f"{nchk} minimal families checked, image-form PairKill (kill 4, leave trivial): {ok}")

# ---------------------------------------------------------------- Part C
def partC():
    fn = os.path.join(os.path.dirname(__file__), "opt_w2c.txt")
    n = 4; NT = 16; mask = 0xFFFF
    var = [sum(1 << t for t in range(NT) if (t >> i) & 1) for i in range(n)]
    lines = open(fn).read().strip().split('\n')[1:]
    # type codes from kills.py: 0 AND,1 u&~v,2 ~u&v,3 OR,4 XOR (as functions of inputs u,v)
    def opf(ty, u, v):
        return [u & v, u & ~v & mask, ~u & v & mask, u | v, u ^ v][ty]
    triv = set([0, mask] + var + [mask ^ v for v in var])
    def nrm(f): return mask ^ f if f & 1 else f
    def N(S): return len({nrm(f) for f in S if f not in triv})
    # variables 0,1 = MSB,LSB of a; 2,3 = MSB,LSB of b (checked: output gate = [a<=b])
    f_le = 0
    for t in range(NT):
        A = ((t >> 0) & 1) * 2 + ((t >> 1) & 1); B = ((t >> 2) & 1) * 2 + ((t >> 3) & 1)
        if A <= B: f_le |= 1 << t
    targets = {f_le: "LE2", mask ^ f_le: "LE2 (complement)"}
    tot = 0; stat = {}; stat2 = {}
    for L in lines:
        gates = [(int(m[0]), int(m[1]), int(m[2]), int(m[3])) for m in re.findall(r'(\d+):(\d+)\((\d+),(\d+)\)', L)]
        S = set(); fn_ = {v: v for v in var}
        for f, ty, a, b in gates:
            S.add(f)
            assert opf(ty, a, b) == f, "gate decode"
        out = max(S, key=lambda f: 0)  # unused
        # output = the function equal to LE
        outs = [f for f in S if f in targets]
        assert outs, "no LE output"
        tot += 1
        best = {}
        msb = {}
        for u, w in itertools.permutations(range(n), 2):
            for al, be in itertools.product((0, 1), repeat=2):
                def fix(g):
                    r = 0
                    for t in range(NT):
                        t2 = (t & ~(1 << u) & ~(1 << w)) | (al << u) | (be << w)
                        if (g >> t2) & 1: r |= 1 << t
                    return r
                S2 = {fix(g) for g in S}
                loss = N(S) - N(S2)
                best[(u, w, al, be)] = (loss, N(S2))
                if (u, w) == (0, 2) and (al, be) in ((0, 0), (1, 1)):
                    msb[(al, be)] = (loss, N(S2))
        m = max(v[0] for v in best.values())
        stat[m] = stat.get(m, 0) + 1
        mm = max(v[0] for v in msb.values())
        stat2[mm] = stat2.get(mm, 0) + 1
    print(f"[C] {tot} optimal LE_2 circuits (N=5 each); best pair-fixing loss per circuit: {stat} "
          f"; restricted to the tie (a1=b1=0 or 1), leaving LE_1: {stat2} (loss 4 leaves N=1 = LE_1, one gate)")

if __name__ == "__main__":
    partA(); partB(); partC()
