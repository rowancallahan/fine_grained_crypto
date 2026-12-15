"""Class-level annealer for PhiLemmaK2 adversary.  State: topologically ordered list of gate tables with defs[t] = (op4, ta, tb)
(ta/tb = tables of operands; 0 = const).  Moves re-realise a gate (or the dependents of a deleted gate) using fresh gates, then drop dead gates.
usage: phik2_cls.py seedfile secs rngseed out.json [wsum]"""
import sys, time, random, math, json
from phik2 import *

class State:
    def __init__(s, ev, order, defs):
        s.ev = ev; s.order = order; s.defs = defs
    @staticmethod
    def from_gates(ev, gates):
        wires = ev.tables(gates); V = ev.V; order = []; defs = {}
        base = set(wires[:V]) | {0, ev.FULL}
        seen = set(base) | {t ^ ev.FULL for t in base}
        for i, (op, a, b) in enumerate(gates):
            t = wires[V + i]
            if t in seen: continue
            seen.add(t); seen.add(t ^ ev.FULL)
            order.append(t); defs[t] = (op, 0 if a == -1 else wires[a], 0 if b == -1 else wires[b])
        st = State(ev, order, defs); st.compact(); return st
    def compact(s):
        ev = s.ev; need = {}
        pos = {}
        for t in s.order: pos[t] = 1; pos[t ^ ev.FULL] = t
        st = []
        for t in s.order:
            if min(t, t ^ ev.FULL) in ev.Fcs: st.append(t)
        live = set()
        base = set(ev.vt) | {0, ev.FULL}
        while st:
            t = st.pop()
            if t in live: continue
            live.add(t)
            _, a, b = s.defs[t]
            for x in (a, b):
                if x in base or x ^ ev.FULL in base: continue
                y = x if x in s.defs else x ^ ev.FULL
                st.append(y)
        s.order = [t for t in s.order if t in live]
        s.defs = {t: s.defs[t] for t in s.order}
    def classes_ok(s):
        ev = s.ev
        cs = {min(t, t ^ ev.FULL) for t in s.order}
        return ev.Fcs <= cs
    def score(s):
        ev = s.ev
        non = [t for t in s.order if min(t, t ^ ev.FULL) not in ev.Fcs and min(t, t ^ ev.FULL) not in ev.triv]
        U = [ev.FULL] + ev.vt + non
        d0 = rank(U)
        rl = [d0 - rank([u & M for u in U]) - ev.w for _, _, M in ev.masks]
        return max(rl), sum(rl), len(s.order)
    def rl(s):
        ev = s.ev
        non = [t for t in s.order if min(t, t ^ ev.FULL) not in ev.Fcs and min(t, t ^ ev.FULL) not in ev.triv]
        U = [ev.FULL] + ev.vt + non
        d0 = rank(U)
        return [d0 - rank([u & M for u in U]) - ev.w for _, _, M in ev.masks]
    def to_gates(s):
        ev = s.ev; V = ev.V; idx = {0: -1}
        for i, v in enumerate(ev.vt): idx[v] = i
        out = []
        def ref(x):
            if x in idx: return idx[x], False
            return idx[x ^ ev.FULL], True
        if any(ev.FULL in (a, b) for _, a, b in s.defs.values()):
            out.append(((1, 1, 1, 1), -1, -1)); idx[ev.FULL] = V
        for t in s.order:
            op, a, b = s.defs[t]
            ia, ca = ref(a); ib, cb = ref(b)
            # operand complement: reindex op table
            o = [0] * 4
            for p in (0, 1):
                for q in (0, 1):
                    o[(p << 1) | q] = op[((p ^ ca) << 1) | (q ^ cb)]
            out.append((tuple(o), ia, ib)); idx[t] = V + len(out) - 1
        return out

def realise(ev, T, A, B):
    FULL = ev.FULL
    regs = ((A ^ FULL) & (B ^ FULL), (A ^ FULL) & B, A & (B ^ FULL), A & B)
    op = []
    for R in regs:
        x = T & R
        if x == 0: op.append(0)
        elif x == R: op.append(1)
        else: return None
    return tuple(op)

def avail_before(st, t):
    ev = st.ev; res = list(ev.vt) + [0]
    for u in st.order:
        if u == t: break
        res.append(u)
    return res

def find_real(ev, T, pool, rng, extra=(), tries=300):
    """realise T from two tables in pool (+extra, which must be used if given)"""
    ex = list(extra); cands = []
    allp = pool + ex
    if ex:
        for e in ex:
            for z in rng.sample(pool, min(len(pool), 80)):
                for A, B in ((e, z), (z, e)):
                    op = realise(ev, T, A, B)
                    if op: cands.append((op, A, B))
        return rng.choice(cands) if cands else None
    for _ in range(tries):
        A = rng.choice(pool); B = rng.choice(pool)
        op = realise(ev, T, A, B)
        if op and (A != B): cands.append((op, A, B))
        if len(cands) >= 4: break
    return rng.choice(cands) if cands else None

def fresh_gate(ev, pool, rng):
    A = rng.choice(pool); B = rng.choice(pool)
    if A == B or A == B ^ ev.FULL: return None
    while True:
        op = tuple(rng.randint(0, 1) for _ in range(4))
        if op not in ((0,)*4, (1,)*4): break
    FULL = ev.FULL; r = 0
    if op[0]: r |= (A ^ FULL) & (B ^ FULL)
    if op[1]: r |= (A ^ FULL) & B
    if op[2]: r |= A & (B ^ FULL)
    if op[3]: r |= A & B
    return r, (op, A, B)

def mutate(st, rng):
    ev = st.ev; order = list(st.order); defs = dict(st.defs)
    base = set(ev.vt) | {0, ev.FULL}
    have = lambda t: t in base or (t ^ ev.FULL) in base or t in defs or (t ^ ev.FULL) in defs
    mv = rng.random()
    if mv < 0.5:                       # re-realise one gate with 1 or 2 fresh gates
        d = rng.choice(order); i = order.index(d)
        pool = list(ev.vt) + [0] + order[:i]
        nf = rng.choice((0, 1, 1, 2)); frs = []
        for _ in range(nf):
            fg = fresh_gate(ev, pool + [f for f, _ in frs], rng)
            if fg is None or have(fg[0]) or any(fg[0] in (f, f ^ ev.FULL) for f, _ in frs) or min(fg[0], fg[0]^ev.FULL) in ev.triv: return None
            frs.append(fg)
        if frs:
            r = find_real(ev, d, pool + [f for f, _ in frs[:-1]], rng, extra=[frs[-1][0]])
        else: r = find_real(ev, d, pool, rng)
        if r is None: return None
        # fresh gates must be used: the last one used by d; earlier ones feed later fresh gate by construction (random) -> compaction handles
        newo = order[:i]
        for f, df in frs: newo.append(f); defs[f] = df
        newo.append(d); defs[d] = r
        order2 = newo + order[i + 1:]
    else:                              # delete a gate g, re-realise its dependents
        cand = [t for t in order if min(t, t ^ ev.FULL) not in ev.Fcs]
        if not cand: return None
        g = rng.choice(cand)
        order2 = [t for t in order if t != g]; del defs[g]
        deps = [t for t in order2 if g in (defs[t][1], defs[t][2]) or (g ^ ev.FULL) in (defs[t][1], defs[t][2])]
        for d in deps:
            i = order2.index(d); pool = list(ev.vt) + [0] + order2[:i]
            r = find_real(ev, d, pool, rng)
            if r is None:
                fg = None
                for _ in range(30):
                    fg = fresh_gate(ev, pool, rng)
                    if fg is None or have(fg[0]) or min(fg[0], fg[0]^ev.FULL) in ev.triv: fg = None; continue
                    r = find_real(ev, d, pool, rng, extra=[fg[0]])
                    if r is not None: break
                    fg = None
                if r is None: return None
                order2.insert(i, fg[0]); defs[fg[0]] = fg[1]
            defs[d] = r
    ns = State(ev, order2, defs)
    ns.compact()
    return ns

def anneal(ev, st, secs, rng, wsum=0.3, T0=1.0, log=False):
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
        if log and it % 2000 == 0: print(' it', it, 'acc', acc, 'cur', cur, 'best', best[0], flush=True)
    return best, it, acc

if __name__ == '__main__':
    fn, secs, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    wsum = float(sys.argv[5]) if len(sys.argv) > 5 else 0.3
    c = load(fn); ev = Ev2(c['n'], c['w']); rng = random.Random(seed)
    st = State.from_gates(ev, c['gates']); s0 = st.score()
    T0 = float(sys.argv[6]) if len(sys.argv) > 6 else 1.0
    (sc, bst), it, acc = anneal(ev, st, secs, rng, wsum, T0)
    g = bst.to_gates()
    print(f"{fn} seed={seed} start={s0} best={sc} iters={it} acc={acc}", flush=True)
    json.dump(dict(n=c['n'], w=c['w'], gates=[[list(o), a, b] for o, a, b in g], outputs=[]), open(out, 'w'))
