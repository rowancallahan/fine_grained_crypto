"""NAND-only tools: exact SAT synthesis, window resynthesis, cleanup, kill measures, XOR masking.

A NAND circuit is a circ.Circ whose gates are all [a, b, [1,1,1,0]] (inverter = NAND(x,x)).
DO NOT run circ.simplify on these (it is B2-oriented and creates other gate types).

Kill measures (see kill_* below):
  plain kill   = size(c) - size(residual) where residual = NAND constant propagation of the fixing
                 (NAND with a 0 input -> constant 1; with a 1 input -> inverter of the other input
                 (a gate, unless the other input is itself an inverter, then the pair cancels to the
                 inner wire); NAND(x,x) -> inverter; NAND(x, NOT x) -> 1; NO structural hashing,
                 NO function merging), followed by dead-code removal; outputs that become constant
                 cost nothing (not realised); outputs that are inverters of something cost their gate.
  semantic kill = N_cls - M.  Classes = distinct functions (exact truth tables over all 2^nw inputs
                 when nw <= 16, else signatures on 2048 random rows) of non-constant, non-literal
                 wires; NO complement merging (an inverted copy of a wire is a different class, it
                 costs a NAND).  N_cls (no fixing) and M (after fixing, in the restricted circuit) are
                 both the size of the closure from the non-constant output functions where every
                 class is realised by its lowest-index representative gate and the closure follows
                 the representative's two fan-in functions, stopping at constants and literals
                 (inputs that are still free).  So a fan-in cone that is dead after fixing costs 0.
  Residual target: always 'all outputs of the restricted circuit, constants dropped'.  For a sorter
                 with key i fixed to 0^w (1^w) this is exactly the (n-1)-key sorter on output
                 positions 1..n-1 (0..n-2) (the other output block is the constant), for any i.
                 For a checker with key 0 := 0^w or key n-1 := 1^w it is the (n-1)-key checker; for
                 other fixings it is the restricted single output (a trivial/shrunk function), i.e.
                 'what the circuit still has to compute'.
"""
import itertools
import random
import time
from pysat.solvers import Solver
from circ import (Circ, full_inputs, input_patterns, apply_tt, FULL_LIMIT, verify, tables,
                  dead)
import resynth as RS

NAND = [1, 1, 1, 0]
R_SIG = 2048


# ------------------------------------------------------------------ exact NAND synthesis
def _nand_synth(N, rows, T, s, solver='cadical153', force=None, noinput_out=False):
    R = len(rows)
    inp = [[(x >> p) & 1 for x in rows] for p in range(N)]
    W = N + s
    cnt = itertools.count(1)
    X = {(i, r): next(cnt) for i in range(N, W) for r in range(R)}
    S = {(i, j, k): next(cnt) for i in range(N, W) for k in range(i) for j in range(k + 1)}
    G = {}
    cl = []
    for h, t in enumerate(T):
        opts = []
        for i in range(W):
            if i < N:
                if not noinput_out and inp[i] == list(t):
                    G[h, i] = next(cnt); opts.append(G[h, i])
            else:
                G[h, i] = next(cnt); opts.append(G[h, i])
                for r in range(R):
                    cl.append([-G[h, i], X[i, r] if t[r] else -X[i, r]])
        if not opts:
            return ('UNSAT',)
        cl.append(opts)

    for i in range(N, W):
        cl.append([S[i, j, k] for k in range(i) for j in range(k + 1)])
        for k in range(i):
            for j in range(k + 1):
                sv = S[i, j, k]
                for r in range(R):
                    for a in {j, k}:            # operand = 0 -> X = 1
                        if a < N:
                            if inp[a][r] == 1: continue
                            cl.append([-sv, X[i, r]])
                        else:
                            cl.append([-sv, X[a, r], X[i, r]])
                    c = [-sv, -X[i, r]]
                    ok = True
                    for a in {j, k}:
                        if a < N:
                            if inp[a][r] == 0: ok = False; break
                        else:
                            c.append(-X[a, r])
                    if ok: cl.append(c)
        # not-useless: every gate feeds a later gate or an output
        use = [S[i2, j, k] for i2 in range(i + 1, W) for k in range(i2) for j in range(k + 1) if i in (j, k)]
        use += [G[h, i] for h in range(len(T))]
        cl.append(use)
    # symmetry: adjacent independent gates are ordered by (k, j)
    for i in range(N, W - 1):
        for kA in range(i):
            for jA in range(kA + 1):
                for kB in range(i):               # B does not use wire i
                    for jB in range(kB + 1):
                        if (kB, jB) < (kA, jA):
                            cl.append([-S[i, jA, kA], -S[i + 1, jB, kB]])
    if force:
        for (i, j, k) in force:
            cl.append([S[i, j, k]])
    sol = Solver(name=solver, bootstrap_with=cl)
    ok = sol.solve()
    if not ok:
        sol.delete(); return ('UNSAT',)
    m = set(l for l in sol.get_model() if l > 0)
    sol.delete()
    gates = []
    for i in range(N, W):
        (j, k) = [(j, k) for k in range(i) for j in range(k + 1) if S[i, j, k] in m][0]
        gates.append([j, k, list(NAND)])
    outs = [[i for i in range(W) if (h, i) in G and G[h, i] in m][0] for h in range(len(T))]
    return ('SAT', gates, outs)


def _worker(q, args):
    q.put(_nand_synth(*args))


def nand_synth(N, rows, T, s, timeout=None, solver='cadical153', force=None):
    """Exact NAND-only synthesis with <= s gates (unused gates are forbidden, so exactly s are
    present after the 'used' constraint; SAT => a circuit of exactly s gates).  rows: distinct input
    integers (bit p = input p), T[h][r] = target of output h on rows[r]; rows not listed are
    don't-cares.  Outputs may be any wire including inputs; no output complementation.
    Returns ('SAT', gates, outputs) | ('UNSAT',) | ('TIMEOUT',).  Runs in a forked child."""
    if timeout is None:
        return _nand_synth(N, rows, T, s, solver, force)
    import multiprocessing as mp
    ctx = mp.get_context('fork')
    q = ctx.Queue()
    pr = ctx.Process(target=_worker, args=(q, (N, rows, T, s, solver, force)))
    pr.start()
    try:
        res = q.get(timeout=timeout)
    except Exception:
        res = ('TIMEOUT',)
    pr.terminate(); pr.join()
    return res


def check_nand_synth(N, rows, T, gates, outs):
    for r, x in enumerate(rows):
        v = [(x >> p) & 1 for p in range(N)]
        for a, b, tt in gates:
            v.append(1 - (v[a] & v[b]))
        for h, o in enumerate(outs):
            assert v[o] == T[h][r], (r, h)
    return True


def nand_synth_min(N, rows, T, smax, timeout=60, smin=0):
    """smallest s in [smin, smax] with a SAT answer; returns (s, gates, outs, status) where status
    is 'optimal' (all smaller s UNSAT) or 'upper-bound' (some smaller s timed out)."""
    status = 'optimal'
    for s in range(smin, smax + 1):
        res = nand_synth(N, rows, T, s, timeout)
        if res[0] == 'SAT':
            return s, res[1], res[2], status
        if res[0] == 'TIMEOUT':
            status = 'upper-bound'
    return None, None, None, status


# ------------------------------------------------------------------ cleanup / restriction
def _rebuild(c, fixed=None, hashing=True, const_outputs=True):
    """NAND-semantics constant propagation + inverter cancellation (+ optional structural hashing).
    Returns (circuit, output refs) ; refs are ('c', v) or ('w', wire)."""
    N = c.N
    out = Circ(N)
    fixed = fixed or {}
    ref = [('c', fixed[p]) if p in fixed else ('w', p) for p in range(N)]
    notof = {}                      # new wire -> wire it inverts
    H = {}

    def mk_not(r):
        if r[0] == 'c': return ('c', 1 - r[1])
        x = r[1]
        if x in notof: return ('w', notof[x])
        if hashing and (x, x) in H: return ('w', H[x, x])
        g = out.gate(x, x, NAND); notof[g] = x
        if hashing: H[x, x] = g
        return ('w', g)

    def mk_nand(ra, rb):
        if ra[0] == 'c' and rb[0] == 'c': return ('c', 1 - (ra[1] & rb[1]))
        if ra[0] == 'c': return ('c', 1) if ra[1] == 0 else mk_not(rb)
        if rb[0] == 'c': return ('c', 1) if rb[1] == 0 else mk_not(ra)
        a, b = ra[1], rb[1]
        if a == b: return mk_not(ra)
        if notof.get(a) == b or notof.get(b) == a: return ('c', 1)
        if a > b: a, b = b, a
        if hashing and (a, b) in H: return ('w', H[a, b])
        g = out.gate(a, b, NAND)
        if hashing: H[a, b] = g
        return ('w', g)

    for a, b, tt in c.gates:
        assert tt == NAND, 'not a NAND circuit'
        ref.append(mk_nand(ref[a], ref[b]))
    orefs = [ref[o] for o in c.outputs]
    return out, orefs


def nand_cleanup(c, keep_const_outputs=True):
    """constant propagation, double-inverter cancellation, structural hashing, dead-code removal;
    stays NAND-only.  Constant outputs are realised (1 = NAND(x, NOT x), 0 = NOT 1)."""
    out, orefs = _rebuild(c, None, hashing=True)
    cache = {}
    outs = []
    for r in orefs:
        if r[0] == 'w': outs.append(r[1]); continue
        if 'one' not in cache:
            x = 0
            nx = out.gate(x, x, NAND)
            cache['one'] = out.gate(x, nx, NAND)
        if r[1] == 1: outs.append(cache['one'])
        else:
            if 'zero' not in cache: cache['zero'] = out.gate(cache['one'], cache['one'], NAND)
            outs.append(cache['zero'])
    out.outputs = outs
    return dead(out)


def nand_restrict_size(c, fixed):
    """plain residual size after fixing inputs (no hashing/merging; constant outputs free)"""
    out, orefs = _rebuild(c, fixed, hashing=False)
    out.outputs = [r[1] for r in orefs if r[0] == 'w']
    return dead(out).size


# ------------------------------------------------------------------ kill measures
def axis_fixings(n, w, axis):
    """list of (label, fixed dict). axis in bit | key | layer"""
    res = []
    if axis == 'bit':
        for p in range(n * w):
            for b in (0, 1):
                res.append(((p, b), {p: b}))
    elif axis == 'key':
        for i in range(n):
            for b in (0, 1):
                res.append(((i, b), {i * w + j: b for j in range(w)}))
    elif axis == 'layer':
        for j in range(w):
            for b in (0, 1):
                res.append(((j, b), {i * w + j: b for i in range(n)}))
    else:
        raise ValueError(axis)
    return res


class Kill:
    """kill evaluator for one NAND circuit"""

    def __init__(self, c, n, w, seed=0):
        self.c, self.n, self.w = c, n, w
        N = c.N
        if N <= FULL_LIMIT:
            self.words, self.mask = full_inputs(N)
            self.exact = True
        else:
            rng = random.Random(seed)
            rows = [rng.getrandbits(N) for _ in range(R_SIG)]
            self.words, self.mask = input_patterns(N, rows), (1 << R_SIG) - 1
            self.exact = False
        self.Ncls = self._classes({})
        self.plain_base = c.size

    def _classes(self, fixed):
        c, N, mask = self.c, self.c.N, self.mask
        v = list(self.words)
        for p, b in fixed.items():
            v[p] = mask if b else 0
        for a, b, _ in c.gates:
            v.append(~(v[a] & v[b]) & mask)
        lits = {v[p] for p in range(N) if p not in fixed}
        rep = {}
        for x in range(N, N + c.size):
            f = v[x]
            if f == 0 or f == mask or f in lits: continue
            rep.setdefault(f, x)
        seen = set()
        stack = []
        for o in c.outputs:
            f = v[o]
            if f == 0 or f == mask or f in lits or f in seen: continue
            seen.add(f); stack.append(f)
        while stack:
            f = stack.pop()
            a, b, _ = c.gates[rep[f] - N]
            for y in (a, b):
                g = v[y]
                if g == 0 or g == mask or g in lits or g in seen: continue
                seen.add(g); stack.append(g)
        return len(seen)

    def sem(self, fixed):
        return self.Ncls - self._classes(fixed)

    def plain(self, fixed):
        return self.plain_base - nand_restrict_size(self.c, fixed)

    def table(self, axes=('bit', 'key', 'layer'), kinds=('sem', 'plain')):
        """{axis: {kind: (max over choices, argmax label, min over choices)}}"""
        res = {}
        for ax in axes:
            fx = axis_fixings(self.n, self.w, ax)
            res[ax] = {}
            for kd in kinds:
                vals = [(self.sem(f) if kd == 'sem' else self.plain(f), lab) for lab, f in fx]
                mx = max(vals, key=lambda t: t[0])
                res[ax][kd] = (mx[0], mx[1], min(t[0] for t in vals))
        return res


# ------------------------------------------------------------------ window resynthesis
def _try_window(c, W, vals, mask, timeout, slack_s=0, rng=None, improve=True):
    """improve=True: smallest strictly smaller replacement; else a (random-forced) replacement of
    size |W|..|W|+slack_s for diversification. Returns (I, O, gates, outs) or None."""
    N = c.N
    Wl = sorted(W)
    I = sorted({x for g in Wl for x in c.gates[g - N][:2] if x not in W})
    fo = RS.fanouts(c)
    # convexity: no window input may depend on a window gate (else the substitution is cyclic)
    Iset = set(I)
    seen = set(); stack = [g for g in Wl]
    while stack:
        g = stack.pop()
        for h in fo[g]:
            if h in W or h in seen: continue
            if h in Iset: return None
            seen.add(h); stack.append(h)
    outs = set(c.outputs)
    O = [g for g in Wl if g in outs or any(h not in W for h in fo[g])]
    m = len(I)
    if vals is not None:
        rows = []
        for a in range(1 << m):
            t = mask
            for p, x in enumerate(I):
                t &= vals[x] if (a >> p) & 1 else ~vals[x] & mask
                if not t: break
            if t: rows.append(a)
    else:
        rows = list(range(1 << m))
    T = [[0] * len(rows) for _ in O]
    for r, a in enumerate(rows):
        v = {x: (a >> p) & 1 for p, x in enumerate(I)}
        for g in Wl:
            ga, gb, _ = c.gates[g - N]
            v[g] = 1 - (v[ga] & v[gb])
        for h, g in enumerate(O):
            T[h][r] = v[g]
    if improve:
        for s in range(0, len(W)):
            res = nand_synth(m, rows, T, s, timeout=timeout)
            if res[0] == 'SAT': return I, O, res[1], res[2]
            if res[0] == 'TIMEOUT': return None
        return None
    s = len(W) + (rng.randint(0, slack_s) if slack_s else 0)
    i = m + rng.randrange(s)
    k = rng.randrange(i); j = rng.randrange(k + 1)
    res = nand_synth(m, rows, T, s, timeout=timeout, force=[(i, j, k)])
    if res[0] == 'SAT': return I, O, res[1], res[2]
    return None


def nand_substitute(c, W, I, O, ngates, nouts):
    d = RS.substitute(c, W, I, O, ngates, nouts)
    return d


def nand_window_resynth(c, kind, n, w, K=8, maxin=7, timeout=10, tries=100, seed=0, log=None,
                        deadline=None):
    """repeatedly replace random windows by strictly smaller NAND sub-circuits (equivalence required
    only on window-input patterns that occur: exhaustive tables for N <= 16, all patterns else);
    every accepted change is cleaned up and re-verified; stops after `tries` consecutive failures."""
    rng = random.Random(seed)
    c = nand_cleanup(c)
    verify(c, kind, n, w)
    stale = 0
    while stale < tries and c.size > 1 and (deadline is None or time.time() < deadline):
        vals, mask = tables(c) if c.N <= FULL_LIMIT else (None, None)
        root = c.N + rng.randrange(c.size)
        W = RS.window(c, root, rng.randint(3, K), maxin, rng)
        to = timeout if deadline is None else max(1, min(timeout, deadline - time.time()))
        r = _try_window(c, W, vals, mask, to)
        if r is None:
            stale += 1; continue
        I, O, ng, no = r
        d = nand_cleanup(nand_substitute(c, W, I, O, ng, no))
        verify(d, kind, n, w)
        if d.size < c.size:
            if log: log(f'  {kind}({n},{w}): {c.size} -> {d.size}')
            c = d; stale = 0
        else:
            stale += 1
    return c


def anneal(c, kind, n, w, objective, size_cap, iters_deadline, seed=0, K=7, maxin=6, timeout=6,
           slack=0, p_improve=0.3, worse_p=0.15, log=None):
    """random function-preserving local rewrites (window re-synthesis with a random forced gate, or
    strict improvement).  objective(circ) -> number to minimise; moves are accepted if size <=
    size_cap and objective <= current + slack (or, with probability worse_p, a worse objective by
    at most 1 + slack).  Returns (best circuit, best objective, history of accepted (size, obj))."""
    rng = random.Random(seed)
    cur = nand_cleanup(c)
    fcur = objective(cur)
    best, fbest = cur, fcur
    hist = [(cur.size, fcur)]
    while time.time() < iters_deadline:
        vals, mask = tables(cur) if cur.N <= FULL_LIMIT else (None, None)
        root = cur.N + rng.randrange(cur.size)
        W = RS.window(cur, root, rng.randint(3, K), maxin, rng)
        to = max(1, min(timeout, iters_deadline - time.time()))
        imp = rng.random() < p_improve
        r = _try_window(cur, W, vals, mask, to, slack_s=1, rng=rng, improve=imp)
        if r is None: continue
        I, O, ng, no = r
        d = nand_cleanup(nand_substitute(cur, W, I, O, ng, no))
        if d.size > size_cap: continue
        fd = objective(d)
        if fd <= fcur + slack or (fd <= fcur + 1 + slack and rng.random() < worse_p):
            verify(d, kind, n, w)
            cur, fcur = d, fd
            hist.append((cur.size, fcur))
            if (fcur, cur.size) < (fbest, best.size):
                best, fbest = cur, fcur
                if log: log(f'    best obj {fbest} size {best.size}')
    return best, fbest, hist


# ------------------------------------------------------------------ XOR masking
def nand_xor(out, a, b):
    m = out.gate(a, b, NAND)
    return out.gate(out.gate(a, m, NAND), out.gate(b, m, NAND), NAND)


def mask_circuit(c, k, rng, internal_only=True):
    """XOR masking in NAND: pick k (wire v, mask wire m) pairs, m an earlier wire (input or gate)
    with m != v; replace v by u = (v XOR m) XOR m (two 4-NAND XORs, 8 gates of overhead per mask);
    all consumers of v (and outputs) use u.  Function preserving; NOT cleaned (so the masking
    structure stays; only dead code removed)."""
    N = c.N
    gates = list(range(N, N + c.size))
    vs = rng.sample(gates, min(k, len(gates)))
    mask_of = {}
    for v in vs:
        mask_of[v] = rng.randrange(v)
    out = Circ(N)
    new = list(range(N))
    for gi, (a, b, tt) in enumerate(c.gates):
        x = N + gi
        g = out.gate(new[a], new[b], NAND)
        if x in mask_of:
            mm = new[mask_of[x]]
            t = nand_xor(out, g, mm)
            g = nand_xor(out, t, mm)
        new.append(g)
    out.outputs = [new[o] for o in c.outputs]
    return dead(out)
