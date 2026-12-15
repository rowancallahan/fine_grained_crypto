"""Class-level annealer where ALL affine functions are free wires (they are SL-buildable by XOR chains and add nothing to
span(1,inputs,.)).  State = ordered list Q of non-affine classes (outputs + non-output); defs[t] = (op4, ta, tb), operands = affine tables,
inputs, or earlier members of Q.  Score = max over (k,c) of rl_no.   usage: phik2_aff.py seedfile secs rngseed out.json [wsum] [T0]"""
import sys, time, random, math, json, itertools
from phik2 import *

class Ctx:
    def __init__(s, n, w):
        s.ev = Ev2(n, w); ev = s.ev; V = ev.V; FULL = ev.FULL
        aff = []
        for m in range(1, 1 << V):
            t = 0
            for v in range(V):
                if (m >> v) & 1: t ^= ev.vt[v]
            aff.append(t)
        s.aff = aff                                   # one representative per nonconstant affine class
        s.affset = set(aff) | {t ^ FULL for t in aff} | {0, FULL}
        s.Fl = list(ev.Fcs)

def op_apply(op, A, B, FULL):
    r = 0
    if op[0]: r |= (A ^ FULL) & (B ^ FULL)
    if op[1]: r |= (A ^ FULL) & B
    if op[2]: r |= A & (B ^ FULL)
    if op[3]: r |= A & B
    return r

def realise(FULL, T, A, B):
    regs = ((A ^ FULL) & (B ^ FULL), (A ^ FULL) & B, A & (B ^ FULL), A & B)
    op = []
    for R in regs:
        x = T & R
        if x == 0: op.append(0)
        elif x == R: op.append(1)
        else: return None
    return tuple(op)

class State:
    def __init__(s, cx, order, defs): s.cx = cx; s.order = order; s.defs = defs
    @staticmethod
    def from_gates(cx, gates):
        ev = cx.ev; wires = ev.tables(gates); V = ev.V; order = []; defs = {}; seen = set()
        for i, (op, a, b) in enumerate(gates):
            t = wires[V + i]
            if t in cx.affset or t in seen or (t ^ ev.FULL) in seen: continue
            seen.add(t); order.append(t); defs[t] = (op, 0 if a == -1 else wires[a], 0 if b == -1 else wires[b])
        st = State(cx, order, defs); st.compact(); return st
    def inQ(s, x): return x in s.defs or (x ^ s.cx.ev.FULL) in s.defs
    def compact(s):
        ev = s.cx.ev; FULL = ev.FULL; live = set(); st = []
        for t in s.order:
            if min(t, t ^ FULL) in ev.Fcs: st.append(t)
        while st:
            t = st.pop()
            if t in live: continue
            live.add(t)
            for x in s.defs[t][1:]:
                if x in s.cx.affset: continue
                st.append(x if x in s.defs else x ^ FULL)
        s.order = [t for t in s.order if t in live]; s.defs = {t: s.defs[t] for t in s.order}
    def classes_ok(s):
        ev = s.cx.ev
        cs = {min(t, t ^ ev.FULL) for t in s.order} | {min(t, t ^ ev.FULL) for t in s.cx.aff}
        return ev.Fcs <= cs
    def rl(s):
        ev = s.cx.ev
        non = [t for t in s.order if min(t, t ^ ev.FULL) not in ev.Fcs]
        U = [ev.FULL] + ev.vt + non; d0 = rank(U)
        return [d0 - rank([u & M for u in U]) - ev.w for _, _, M in ev.masks]
    def score(s):
        r = s.rl(); return max(r), sum(r), len(s.order)
    def to_gates(s):
        ev = s.cx.ev; V = ev.V; FULL = ev.FULL; idx = {0: -1}; out = []
        for i, v in enumerate(ev.vt): idx[v] = i
        def get(t):
            if t in idx: return idx[t], False
            if t ^ FULL in idx: return idx[t ^ FULL], True
            # affine: build as XOR of the variables of its support (chain)
            base = t if t in s.cx.affset and min(t, t ^ FULL) == t else t
            tt = t
            vs = [v for v in range(V) if any(True for _ in [0])]
            # decode support by solving over the variable tables: affine = xor of vars (+1)
            m = 0; cur = tt
            # evaluate at assignment 0 for constant, then at unit vectors
            c = cur & 1
            f0 = c
            sup = [v for v in range(V) if ((cur >> (1 << v)) & 1) ^ f0]
            acc = None
            for v in sup:
                if acc is None: acc = ev.vt[v]
                else:
                    nxt = acc ^ ev.vt[v]
                    if nxt not in idx:
                        ia = idx[acc]; out.append(((0, 1, 1, 0), ia, v)); idx[nxt] = V + len(out) - 1
                    acc = nxt
            comp = (f0 == 1)
            return idx[acc], comp
        for t in s.order:
            op, a, b = s.defs[t]
            ia, ca = get(a); ib, cb = get(b)
            o = [0] * 4
            for p in (0, 1):
                for q in (0, 1): o[(p << 1) | q] = op[((p ^ ca) << 1) | (q ^ cb)]
            out.append((tuple(o), ia, ib)); idx[t] = V + len(out) - 1
        return out

def cands_for(cx, T, firsts, Zlist, rng, limit=6):
    FULL = cx.ev.FULL; res = []
    for A in firsts:
        for B in Zlist:
            if A == B: continue
            op = realise(FULL, T, A, B)
            if op: res.append((op, A, B))
        if len(res) >= limit: break
    return res

def find_real(cx, T, pool, rng, extra=None):
    """pool: earlier non-affine tables; extra: table that MUST be one operand"""
    FULL = cx.ev.FULL; aff = cx.aff
    Z = list(pool) + (aff if len(aff) <= 700 else rng.sample(aff, 700))
    res = []
    # XOR with affine: T ^ A affine
    for A in ([extra] if extra is not None else pool):
        for cc in (0, FULL):
            if (T ^ A ^ cc) in cx.affset and (T ^ A) not in (0, FULL):
                L = T ^ A ^ cc
                if L in cx.affset and L != 0 and L != FULL: res.append(((0, 1, 1, 0) if cc == 0 else (1, 0, 0, 1), A, L))
    if extra is not None:
        res += cands_for(cx, T, [extra], Z, rng)
    else:
        for A in rng.sample(pool, min(len(pool), 12)) if pool else []:
            res += cands_for(cx, T, [A], Z, rng)
    return rng.choice(res) if res else None

def fresh(cx, pool, rng, ev):
    FULL = ev.FULL
    kind = rng.random()
    if kind < 0.5 or not pool:     # product of two affine forms
        A = rng.choice(cx.aff); B = rng.choice(cx.aff)
    elif kind < 0.8:
        A = rng.choice(pool); B = rng.choice(cx.aff)
    else:
        A = rng.choice(pool); B = rng.choice(pool)
    if A == B or A == B ^ FULL: return None
    while True:
        op = tuple(rng.randint(0, 1) for _ in range(4))
        if op not in ((0,) * 4, (1,) * 4): break
    h = op_apply(op, A, B, FULL)
    if h in cx.affset: return None
    return h, (op, A, B)

def mutate0(st, rng):
    cx = st.cx; ev = cx.ev; FULL = ev.FULL
    order = list(st.order); defs = dict(st.defs)
    have = lambda t: (t in defs) or (t ^ FULL) in defs
    if rng.random() < 0.55:
        i = rng.randrange(len(order)); d = order[i]; pool = order[:i]
        nf = rng.choice((0, 1, 1, 2)); frs = []
        for _ in range(nf):
            fg = fresh(cx, pool + [f for f, _ in frs], rng, ev)
            if fg is None or have(fg[0]) or any(fg[0] in (f, f ^ FULL) for f, _ in frs): return None
            frs.append(fg)
        if frs: r = find_real(cx, d, pool + [f for f, _ in frs[:-1]], rng, extra=frs[-1][0])
        else: r = find_real(cx, d, pool, rng)
        if r is None: return None
        newo = order[:i]
        for f, df in frs: newo.append(f); defs[f] = df
        newo.append(d); defs[d] = r; order2 = newo + order[i + 1:]
    else:
        cand = [t for t in order if min(t, t ^ FULL) not in ev.Fcs]
        if not cand: return None
        g = rng.choice(cand); order2 = [t for t in order if t != g]; del defs[g]
        deps = [t for t in order2 if any(x in (g, g ^ FULL) for x in defs[t][1:])]
        for d in deps:
            i = order2.index(d); pool = order2[:i]
            r = find_real(cx, d, pool, rng)
            if r is None:
                for _ in range(30):
                    fg = fresh(cx, pool, rng, ev)
                    if fg is None or have(fg[0]): continue
                    r = find_real(cx, d, pool, rng, extra=fg[0])
                    if r is not None: break
                if r is None: return None
                order2.insert(i, fg[0]); defs[fg[0]] = fg[1]
            defs[d] = r
    ns = State(cx, order2, defs); ns.compact(); return ns


def move_prod(st, rng):
    """pick gate d, find product h=Y&Z (polarities) of pool/affine with d^h affine; realise d = h xor L"""
    cx = st.cx; ev = cx.ev; FULL = ev.FULL
    order = list(st.order); defs = dict(st.defs)
    i = rng.randrange(len(order)); d = order[i]; pool = order[:i]
    Zs = list(pool) + (cx.aff if len(cx.aff) <= 600 else rng.sample(cx.aff, 600))
    Ys = rng.sample(pool, min(len(pool), 10)) + rng.sample(cx.aff, min(len(cx.aff), 10))
    hits = []
    for Y in Ys:
        for Z in Zs:
            if Y == Z: continue
            for ya in (0, FULL):
                for za in (0, FULL):
                    h = (Y ^ ya) & (Z ^ za)
                    if h in cx.affset: continue
                    L = d ^ h
                    if L in cx.affset and L not in (0, FULL):
                        hits.append((h, (Y, Z, ya, za, L)))
        if len(hits) > 8: break
    if not hits: return None
    h, (Y, Z, ya, za, L) = rng.choice(hits)
    if h in defs or (h ^ FULL) in defs or d in (h, h ^ FULL): return None
    op = tuple(int(((p ^ (ya != 0)) & (q ^ (za != 0)))) for p in (0, 1) for q in (0, 1))
    defs[h] = (op, Y, Z); defs[d] = ((0, 1, 1, 0), h, L)
    order2 = order[:i] + [h] + order[i:]
    ns = State(cx, order2, defs); ns.compact(); return ns

def mutate(st, rng):
    if rng.random() < 0.4:
        r = move_prod(st, rng)
        if r is not None: return r
    return mutate0(st, rng)

def anneal(cx, st, secs, rng, wsum=0.3, T0=1.0, log=False):
    obj = lambda sc: sc[0] * 3 + sc[1] * wsum + sc[2] * 0.02
    cur = st.score(); best = (cur, st); t0 = time.time(); it = 0; acc = 0
    while time.time() - t0 < secs:
        it += 1
        T = T0 * (1 - (time.time() - t0) / secs) + 0.05
        ns = mutate(st, rng)
        if ns is None or not ns.classes_ok(): continue
        sc = ns.score(); d = obj(sc) - obj(cur)
        if d <= 0 or rng.random() < math.exp(-d / T):
            st, cur = ns, sc; acc += 1
            if obj(cur) < obj(best[0]): best = (cur, st)
        if log and it % 2000 == 0: print(' it', it, acc, cur, best[0], flush=True)
    return best, it, acc

if __name__ == '__main__':
    fn, secs, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    wsum = float(sys.argv[5]) if len(sys.argv) > 5 else 0.3; T0 = float(sys.argv[6]) if len(sys.argv) > 6 else 1.0
    c = load(fn); cx = Ctx(c['n'], c['w']); rng = random.Random(seed)
    st = State.from_gates(cx, c['gates']); s0 = st.score()
    (sc, bst), it, acc = anneal(cx, st, secs, rng, wsum, T0)
    g = bst.to_gates()
    json.dump(dict(n=c['n'], w=c['w'], gates=[[list(o), a, b] for o, a, b in g], outputs=[]), open(out, 'w'))
    chk = cx.ev.rls(g)
    print(f"{fn} seed={seed} start={s0} best={sc} iters={it} acc={acc} recheck={chk}", flush=True)
