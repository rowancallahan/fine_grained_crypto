"""Fast kill'_dce / exact-M machinery.  Circuit = (n,w,gates=[(a,b,op4)],outs) ; wires 0..V-1 vars (var i*w+j = bit j of key i, MSB first),
V+t gate t.  op4 indexed 2*va+vb.  Truth tables = python ints over assignments a in [0,2^V) (var v = bit v of a)."""
import sys, json, random
def setup(n, w):
    V = n*w; S = 1 << V; FULL = (1 << S)-1
    var = [sum(1 << a for a in range(S) if (a >> v) & 1) for v in range(V)]
    want = [0]*V
    for a in range(S):
        ks = sorted(sum(((a >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n))
        for i, k in enumerate(ks):
            for j in range(w):
                if (k >> (w-1-j)) & 1: want[i*w+j] |= 1 << a
    fix = {}
    for k in range(n):
        for val in (0, (1 << w)-1):
            keep = 0
            for a in range(S):
                if all(((a >> (k*w+j)) & 1) == ((val >> (w-1-j)) & 1) for j in range(w)): keep |= 1 << a
            tg = [0]*((n-1)*w)
            for a in range(S):
                if not (keep >> a) & 1: continue
                ks = sorted(sum(((a >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n) if i != k)
                for i, kv in enumerate(ks):
                    for j in range(w):
                        if (kv >> (w-1-j)) & 1: tg[i*w+j] |= 1 << a
            free = [v for v in range(V) if v//w != k]
            fix[(k, val)] = dict(keep=keep, tg=tg, free=free)
    return dict(n=n, w=w, V=V, S=S, FULL=FULL, var=var, want=want, fix=fix)

def wires(E, gates):
    V, FULL = E['V'], E['FULL']; W = list(E['var'])
    for a, b, op in gates:
        A, B = W[a], W[b]; nA, nB = A ^ FULL, B ^ FULL; r = 0
        if op[0]: r |= nA & nB
        if op[1]: r |= nA & B
        if op[2]: r |= A & nB
        if op[3]: r |= A & B
        W.append(r)
    return W

def cls_fn(E, keep):
    return lambda t: min(t & keep, (t ^ E['FULL']) & keep)

def Nclasses(E, W):
    V = E['V']; c = cls_fn(E, E['FULL']); triv = {0} | {c(x) for x in E['var']}
    return len({c(t) for t in W[V:]} - triv)

def fixing(E, gates, W, key, exact=False, maxnodes=200000):
    """returns (M_dce, M_exact or None, N) for fixing key=(k,val)"""
    V = E['V']; F = E['fix'][key]; keep = F['keep']; c = cls_fn(E, keep); cf = cls_fn(E, E['FULL'])
    triv = {0} | {c(E['var'][v]) for v in F['free']}
    wc = [c(t) for t in W]
    targets = {c(t) for t in F['tg']} - triv
    der = {}
    for t, (a, b, op) in enumerate(gates):
        cc = wc[V+t]
        if cc in triv: continue
        der.setdefault(cc, []).append((wc[a], wc[b], V+t))
    if not targets <= set(der): return None
    need = set(); st = list(targets)
    while st:
        x = st.pop()
        if x in need or x in triv: continue
        need.add(x)
        for y in der[x][0][:2]: st.append(y)
    Me = None
    if exact: Me = exact_M(E, gates, wc, triv, targets, der, len(need), maxnodes)
    return len(need), Me

def exact_M(E, gates, wc, triv, targets, der, ub, maxnodes):
    V = E['V']
    def ok(K):
        avail = set(triv)
        for t, (a, b, op) in enumerate(gates):
            cc = wc[V+t]
            if cc in K and cc not in avail and wc[a] in avail and wc[b] in avail: avail.add(cc)
        return targets <= avail
    best = [ub]; nodes = [0]; seen = set()
    def rec(K, pend):
        nodes[0] += 1
        if nodes[0] > maxnodes: return
        pend = [x for x in pend if x not in K and x not in triv]
        if not pend:
            if len(K) < best[0] and ok(K): best[0] = len(K)
            return
        if len(K) + 1 > best[0]-0 and len(K) >= best[0]: return
        if len(K) + len(set(pend)) >= best[0] + 0 and len(K) + len(set(pend)) > best[0]: return
        x = pend[0]
        key = (frozenset(K), frozenset(pend))
        if key in seen: return
        seen.add(key)
        K2 = K | {x}
        if len(K2) > best[0]: return
        for (p, q, _) in der[x]:
            rec(K2, pend[1:] + [p, q])
    rec(frozenset(), sorted(targets))
    return best[0] if nodes[0] <= maxnodes else -best[0]   # negative = upper bound only

def evaluate(E, gates, exact=False):
    W = wires(E, gates); N = Nclasses(E, W); rows = {}
    for key in E['fix']:
        r = fixing(E, gates, W, key, exact)
        if r is None: return None
        rows[key] = (N - r[0], None if r[1] is None else N - abs(r[1]))
    return N, rows

def load_enum(line):
    d = json.loads(line); n, w = d['n'], d['w']
    return n, w, [(a, b, tuple(op)) for a, b, op in d['gates']], d['outputs']
def load_kf(path):
    d = json.load(open(path)); return d['n'], d['w'], [(a, b, tuple(op)) for op, a, b in d['gates']], d['outputs']
