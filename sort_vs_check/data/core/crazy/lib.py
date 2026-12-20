import itertools, sys, time, pickle, random
from pysat.solvers import Cadical153
from pysat.formula import IDPool

# ---------- specs. inputs: var index = level*nkeys + key ; level 0 = top (MSB). row r: bit i = input i
def keyvals(r, n, w):
    return [sum(((r >> (l * n + k)) & 1) << (w - 1 - l) for l in range(w)) for k in range(n)]

def spec_le(w):
    R = 1 << (2 * w); t = 0
    for r in range(R):
        a, b = keyvals(r, 2, w)
        if a <= b: t |= 1 << r
    return 2 * w, [t]

def spec_sort(n, w):
    # outputs: level-major, then rank (0 = min)
    R = 1 << (n * w); outs = [0] * (n * w)
    for r in range(R):
        s = sorted(keyvals(r, n, w))
        for l in range(w):
            for k in range(n):
                if (s[k] >> (w - 1 - l)) & 1: outs[l * n + k] |= 1 << r
    return n * w, outs

def invars(n):
    R = 1 << n
    return [sum(1 << r for r in range(R) if (r >> i) & 1) for i in range(n)]

OPS = {1: 'AND', 2: 'ANDN', 4: 'NAND_', 7: 'OR', 6: 'XOR'}  # code = f01*4? see below
# op encoded as (f10,f01,f11) -> value on (a,b)=(1,0),(0,1),(1,1); normal: f00=0

def evalc(n, gates):
    R = 1 << n; full = (1 << R) - 1
    tts = invars(n)
    for (a, b, op) in gates:
        x, y = tts[a], tts[b]; t = 0
        if op[0]: t |= x & ~y
        if op[1]: t |= ~x & y
        if op[2]: t |= x & y
        tts.append(t & full)
    return tts

def synth(n, r, outs, count=1, tlimit=600, distinct=True, used=True, seed=0, verbose=False, maxfam=None, progress=None, fixed=None, extra=None):
    """enumerate r-gate normal circuits for outs (list of tts); block by FAMILY (set of gate tts).
    returns list of (gates, family frozenset, outidx)"""
    R = 1 << n; full = (1 << R) - 1
    P = IDPool(); cl = []
    X = lambda g, t: P.id(('x', g, t))
    iv = invars(n)
    def lit(node, t):  # literal for value of node at row t (t>=1); inputs constant -> None/True/False
        if node < n: return bool((t >> node) & 1)
        return X(node, t)
    S = {}; F = {}
    for g in range(n, n + r):
        pairs = [(a, b) for b in range(g) for a in range(b)]
        sv = [P.id(('s', g, a, b)) for a, b in pairs]; S[g] = list(zip(pairs, sv))
        cl.append(sv)
        for i in range(len(sv)):
            for j in range(i + 1, len(sv)): cl.append([-sv[i], -sv[j]])
        f = [P.id(('f', g, k)) for k in range(3)]; F[g] = f
        # nondegenerate: exclude 000, (1,0,1)=a, (0,1,1)=b
        cl.append(f[:]); cl.append([-f[0], f[1], -f[2]]); cl.append([f[0], -f[1], -f[2]])
        for (a, b), s in S[g]:
            for t in range(1, R):
                la, lb = lit(a, t), lit(b, t)
                for va in (0, 1):
                    for vb in (0, 1):
                        c = [-s]
                        ok = True
                        for l, v in ((la, va), (lb, vb)):
                            if isinstance(l, bool):
                                if l != bool(v): ok = False
                            else: c.append(-l if v else l)
                        if not ok: continue
                        if va == 0 and vb == 0:
                            cl.append(c + [-X(g, t)])
                        else:
                            fk = f[0] if (va, vb) == (1, 0) else f[1] if (va, vb) == (0, 1) else f[2]
                            cl.append(c + [-fk, X(g, t)]); cl.append(c + [fk, -X(g, t)])
    O = {}
    for h, o in enumerate(outs):
        if o & 1: o = ~o & full
        ov = [P.id(('o', h, g)) for g in range(n, n + r)]; O[h] = ov
        cl.append(ov)
        for g, v in zip(range(n, n + r), ov):
            for t in range(1, R):
                cl.append([-v, X(g, t) if (o >> t) & 1 else -X(g, t)])
    if used:
        for g in range(n, n + r):
            c = [O[h][g - n] for h in range(len(outs))]
            for g2 in range(g + 1, n + r):
                for (a, b), s in S[g2]:
                    if a == g or b == g: c.append(s)
            cl.append(c)
    if distinct:
        for g in range(n, n + r):
            cl.append([X(g, t) for t in range(1, R)])
            for i in range(n):
                cl.append([(-X(g, t) if (t >> i) & 1 else X(g, t)) for t in range(1, R)])
            for h in range(g + 1, n + r):
                c = []
                for t in range(1, R):
                    d = P.id(('d', g, h, t)); c.append(d)
                    cl.append([-d, X(g, t), X(h, t)]); cl.append([-d, -X(g, t), -X(h, t)])
                cl.append(c)
    if extra: extra(P, X, cl, n, r)
    if fixed:
        for g, tt in fixed.items():
            for t in range(1, R): cl.append([X(g, t) if (tt >> t) & 1 else -X(g, t)])
    s = Cadical153(bootstrap_with=cl)
    res = []; t0 = time.time(); E = {}
    def Ev(g, f):
        k = (g, f)
        if k not in E:
            e = P.id(('E', g, f)); E[k] = e
            s.add_clause([e] + [(-X(g, t) if (f >> t) & 1 else X(g, t)) for t in range(1, R)])
        return E[k]
    status = 'exhausted'
    while True:
        if len(res) >= count: status = 'count'; break
        if time.time() - t0 > tlimit: status = 'time'; break
        if not s.solve(): break
        m = set(l for l in s.get_model() if l > 0)
        gates = []
        for g in range(n, n + r):
            (a, b) = [p for p, v in S[g] if v in m][0]
            gates.append((a, b, tuple(1 if F[g][k] in m else 0 for k in range(3))))
        tts = evalc(n, gates)
        fam = frozenset(tts[n:])
        oi = [[g for g in range(n, n + r) if O[h][g - n] in m][0] for h in range(len(outs))]
        res.append((gates, fam, oi))
        if verbose and len(res) % 200 == 0: print(len(res), time.time() - t0, flush=True)
        if progress and len(res) % 25 == 0: progress(res)
        c = []
        for g in range(n, n + r):
            d = P.id(('D', len(res), g)); c.append(d)
            for f in fam: s.add_clause([-d, -Ev(g, f)])
        s.add_clause(c)
    s.delete()
    return res, status

# ---------- restriction / class counting
def classes(fam, D, n, free=None):
    """distinct nontrivial classes of functions restricted to row set D (bitmask). free = inputs that count as trivial"""
    iv = invars(n)
    triv = {0}
    for i in (range(n) if free is None else free):
        x = iv[i] & D; triv.add(min(x, ~x & D))
    out = set()
    for t in fam:
        x = t & D; c = min(x, ~x & D)
        if c not in triv: out.add(c)
    return out

def cube(n, fix):
    """rows where inputs satisfy fix: dict var->0/1"""
    R = 1 << n; D = 0
    for r in range(R):
        if all(((r >> i) & 1) == v for i, v in fix.items()): D |= 1 << r
    return D

def kill(fam, D, n, free=None):
    return len(fam) - len(classes(fam, D, n, free))

def needed(n, gates, D, outs_nodes, free=None):
    """classes needed (cone) to compute outs_nodes on domain D"""
    iv = invars(n); tts = evalc(n, gates)
    triv = {0}
    for i in (range(n) if free is None else free):
        x = iv[i] & D; triv.add(min(x, ~x & D))
    can = lambda t: min(t & D, ~t & D)
    first = {}
    for g in range(n, n + len(gates)):
        c = can(tts[g])
        if c in triv: continue
        first.setdefault(c, g)
    seen = set(); st = list(outs_nodes)
    while st:
        v = st.pop()
        c = can(tts[v])
        if c in triv: continue
        g = first[c]
        if g in seen: continue
        seen.add(g); a, b, _ = gates[g - n]; st += [a, b]
    return len(seen)

def load(name):
    return pickle.load(open('/tmp/claude-0/s/060627261387/scratchpad/crazy/' + name + '.pkl', 'rb'))
def save(name, obj):
    pickle.dump(obj, open('/tmp/claude-0/s/060627261387/scratchpad/crazy/' + name + '.pkl', 'wb'))
