"""SAT-based local resynthesis: replace a window (<= K gates, <= maxin inputs) by a smaller
equivalent sub-circuit.  Equivalence is required only on window-input patterns that actually
occur (exhaustive global truth tables, N <= FULL_LIMIT); for larger N all patterns are required.
Iterate to a fixed point.  Every accepted circuit is re-verified."""
import random
from circ import Circ, simplify, verify, tables, FULL_LIMIT, full_inputs, simulate
from exact import synth


def fanouts(c):
    fo = {w: [] for w in range(c.N + c.size)}
    for gi, (a, b, _) in enumerate(c.gates):
        fo[a].append(c.N + gi)
        if b != a: fo[b].append(c.N + gi)
    return fo


def window(c, root, K, maxin, rng):
    N = c.N
    W = {root}
    def ins(Wset):
        s = set()
        for g in Wset:
            a, b, _ = c.gates[g - N]
            for x in (a, b):
                if x not in Wset: s.add(x)
        return s
    while len(W) < K:
        I = ins(W)
        cand = [x for x in I if x >= N]
        # absorbing gates: outside gates both of whose fanins are in W | I
        if not cand: break
        rng.shuffle(cand)
        cand.sort(key=lambda x: len(ins(W | {x})))
        x = cand[0]
        if len(ins(W | {x})) > maxin: break
        W.add(x)
    # absorb outside gates whose fanins lie in W ∪ inputs (reconvergence), if room
    I = ins(W)
    for gi, (a, b, _) in enumerate(c.gates):
        g = N + gi
        if len(W) >= K: break
        if g not in W and g > min(W) and a in (W | I) and b in (W | I) and (a in W or b in W):
            W.add(g)
    return W


def try_window(c, W, vals, mask, timeout):
    N = c.N
    Wl = sorted(W)
    I = sorted({x for g in Wl for x in c.gates[g - N][:2] if x not in W})
    fo = fanouts(c)
    outs = set(c.outputs)
    O = [g for g in Wl if g in outs or any(h not in W for h in fo[g])]
    m = len(I)
    # occurring patterns
    if vals is not None:
        rows = []
        for a in range(1 << m):
            t = mask
            for p, x in enumerate(I):
                t &= vals[x] if (a >> p) & 1 else ~vals[x]
                if not t: break
            if t: rows.append(a)
    else:
        rows = list(range(1 << m))
    # local simulation
    T = [[0] * len(rows) for _ in O]
    for r, a in enumerate(rows):
        v = {x: (a >> p) & 1 for p, x in enumerate(I)}
        for g in Wl:
            ga, gb, tt = c.gates[g - N]
            v[g] = tt[2 * v[ga] + v[gb]]
        for h, g in enumerate(O):
            T[h][r] = v[g]
    for s in range(0, len(W)):
        res = synth(m, rows, T, s, timeout=timeout)
        if res[0] == 'SAT':
            return I, O, res[1], res[2]
        if res[0] == 'TIMEOUT':
            return None
    return None


def substitute(c, W, I, O, ngates, nouts):
    """replace window W by new gates (inputs indexed into I) and topologically re-sort"""
    N = c.N
    m = len(I)
    node = {}                                  # id -> (a, b, tt)
    for gi, g in enumerate(c.gates):
        if N + gi not in W:
            node[('o', N + gi)] = g
    def nid(q):                                # synth wire q -> id
        if q < m:
            x = I[q]
            return ('o', x) if x >= N else ('i', x)
        return ('n', q)
    for q, (a, b, tt) in enumerate(ngates):
        node[('n', m + q)] = [nid(a), nid(b), tt, True]
    rep = {O[h]: nid(nouts[h]) for h in range(len(O))}
    def ref(x):
        if x in rep: return rep[x]
        return ('o', x) if x >= N else ('i', x)
    for k, g in list(node.items()):
        if len(g) == 4:
            node[k] = (g[0], g[1], g[2])
        else:
            node[k] = (ref(g[0]), ref(g[1]), g[2])
    outs = [ref(o) for o in c.outputs]
    new = Circ(N)
    num = {}
    def emit(x):
        if x[0] == 'i': return x[1]
        if x in num: return num[x]
        stack = [(x, False)]
        while stack:
            y, done = stack.pop()
            if y[0] == 'i' or y in num: continue
            a, b, tt = node[y]
            if done:
                ea = a[1] if a[0] == 'i' else num[a]
                eb = b[1] if b[0] == 'i' else num[b]
                num[y] = new.gate(ea, eb, tt)
            else:
                stack.append((y, True)); stack.append((a, False)); stack.append((b, False))
        return num[x]
    new.outputs = [emit(o) for o in outs]
    return new


def resynth(c, kind, n, w, K=8, maxin=7, timeout=20, tries=200, seed=0, log=None, deadline=None):
    import time
    rng = random.Random(seed)
    c = simplify(c)
    verify(c, kind, n, w)
    stale = 0
    while stale < tries and c.size > 1 and (deadline is None or time.time() < deadline):
        if c.N <= FULL_LIMIT:
            vals, mask = tables(c)
        else:
            vals, mask = None, None
        root = c.N + rng.randrange(c.size)
        W = window(c, root, rng.randint(3, K), maxin, rng)
        to = timeout if deadline is None else max(1, min(timeout, deadline - time.time()))
        r = try_window(c, W, vals, mask, to)
        if r is None:
            stale += 1; continue
        I, O, ng, no = r
        d = simplify(substitute(c, W, I, O, ng, no))
        verify(d, kind, n, w)
        if d.size < c.size:
            if log: log(f'  {kind}({n},{w}): {c.size} -> {d.size}')
            c = d; stale = 0
        else:
            stale += 1
    return c
