"""Functional-substitution analysis of SL families (uses verify_sl.py).  usage: python3 funcsub.py > out.txt"""
import sys, json, os, statistics
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_sl as V_

NETS = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]}

def plain(n, w):
    """plain sorting network of w-bit keys (lexicographic compare-exchange), key0 min; same gate format."""
    V = n * w; gates = []; memo = {}
    def g(op, a, b):
        k = (op, a, b)
        if k not in memo: gates.append([list(op), a, b]); memo[k] = V + len(gates) - 1
        return memo[k]
    XOR, AND, ANB, OR, XNOR = (0,1,1,0), (0,0,0,1), (0,0,1,0), (0,1,1,1), (1,0,0,1)
    K = [[i * w + j for j in range(w)] for i in range(n)]
    for a, b in NETS[n]:
        A, B = K[a], K[b]; t = [g(XOR, A[j], B[j]) for j in range(w)]
        gt = None
        for j in range(w - 1, -1, -1):
            h = g(ANB, A[j], B[j])
            gt = h if gt is None else g(OR, h, g(ANB, gt, t[j]))   # h | (gt & ~t)
        p = [g(AND, gt, t[j]) for j in range(w)]
        K[a] = [g(XOR, A[j], p[j]) for j in range(w)]; K[b] = [g(XOR, B[j], p[j]) for j in range(w)]
    return {'n': n, 'w': w, 'gates': gates, 'outputs': [x for k in K for x in k]}

class Fam:
    def __init__(s, c):
        s.c = c; R = V_.checks(c); s.R = R; s.V = R['V']; s.S = R['S']; s.FULL = R['FULL']
        assert R['valid'] and R['exact'], 'not a sorter family'
        s.T = list(R['wires'][s.V:]); s.want = list(R['want']); s.var0 = R['var']
        s.cur_var = list(s.var0)          # image of each variable
        s.free = set(range(s.V))
        s.gates = c['gates']
        # readers: for var x, list of (gate index, other-input wire)
        s.readers = {x: [] for x in range(s.V)}
        for t, (op, a, b) in enumerate(s.gates):
            if 0 <= a < s.V: s.readers[a].append((t, b, 0, op))
            if 0 <= b < s.V and b != a: s.readers[b].append((t, a, 1, op))
    def canon(s, t): return min(t, t ^ s.FULL)
    def triv(s): return {0} | {s.canon(s.var0[v]) for v in s.free}
    def N(s, T=None):
        T = s.T if T is None else T
        return len({s.canon(t) for t in T} - s.triv())
    def mask(s, x):
        sh = 1 << x; return s.var0[x], sh
    def subst_t(s, t, x, H):
        Mx, sh = s.var0[x], 1 << x
        t0 = t & ~Mx & s.FULL; t1 = t & Mx
        c0 = t0 | (t0 << sh); c1 = t1 | (t1 >> sh)
        return (c0 & ~H & s.FULL) | (c1 & H)
    def indep(s, t, x):
        Mx, sh = s.var0[x], 1 << x
        return ((t & ~Mx & s.FULL) << sh) == (t & Mx)
    def wire(s, w):
        if w == -1: return 0
        return s.cur_var[w] if w < s.V else s.T[w - s.V]
    def apply(s, x, H):
        T2 = [s.subst_t(t, x, H) for t in s.T]; W2 = [s.subst_t(t, x, H) for t in s.want]
        return T2, W2
    def loss_of(s, x, H):
        T2 = [s.subst_t(t, x, H) for t in s.T]
        free = s.free - {x}
        triv = {0} | {s.canon(s.var0[v]) for v in free}
        return s.N() - len({s.canon(t) for t in T2} - triv)
    def commit(s, x, H):
        s.T, s.want = s.apply(x, H); s.free.discard(x)
        s.cur_var[x] = H
    def candidates(s, x, mode):
        """mode: 'const' | 'reader' | 'any'.  yields (label, H)."""
        out = []
        if mode == 'const':
            out = [('0', 0), ('1', s.FULL)]
        elif mode == 'reader':
            seen = set()
            for (t, o, side, op) in s.readers[x]:
                h = s.wire(o)
                if h in seen or h == 0 or not s.indep(h, x): continue
                seen.add(h)
                for cc in (0, 1):
                    H = h ^ (s.FULL if cc else 0)
                    # reader gate (in image) constant?
                    g = s.gates[t][0]; xa = H if True else None
                    A = H; B = h
                    if side == 1: A, B = h, H   # gate inputs (a,b): x on side
                    # x sits on side `side`: a=x if side==0
                    xa = H; ha = h
                    a_t, b_t = (xa, ha) if side == 0 else (ha, xa)
                    r = 0
                    for (p, q), f in zip(((0,0),(0,1),(1,0),(1,1)), g):
                        if f: r |= (a_t if p else a_t ^ s.FULL) & (b_t if q else b_t ^ s.FULL)
                    if r == 0 or r == s.FULL: out.append((f'w{o}^{cc}', H))
        else:
            seenH = set()
            for h in s.T + [s.cur_var[v] for v in s.free if v != x]:
                if h == 0 or h == s.FULL or not s.indep(h, x): continue
                for cc in (0, 1):
                    H = h ^ (s.FULL if cc else 0)
                    if H not in seenH: seenH.add(H); out.append(('h', H))
        return out
    def best(s, x, mode):
        b = (-1, None, None)
        for lab, H in s.candidates(x, mode):
            l = s.loss_of(x, H)
            if l > b[0]: b = (l, lab, H)
        return b
    def out_stats(s):
        triv = s.triv(); cl = [s.canon(t) for t in s.want]
        nt = [c for c in cl if c not in triv]
        return len(nt), len(set(nt))

def table(F):
    res = {}
    for mode in ('const', 'reader', 'any'):
        res[mode] = [F.best(x, mode)[0] for x in range(F.V)]
    return res

def greedy(c, vars_, mode):
    F = Fam(c); N0 = F.N(); free = set(vars_); steps = []; cum = 0
    st0 = F.out_stats(); steps.append((0, 0, st0))
    while free:
        best = None
        for x in sorted(free):
            for m in (('const', 'reader', 'any') if mode == 'any' else ('const', 'reader')):
                l, lab, H = F.best(x, m)
                if H is not None and (best is None or l > best[0]): best = (l, x, H, m)
        l, x, H, m = best
        before = F.N(); F.commit(x, H); free.discard(x)
        cum = N0 - F.N(); steps.append((len(steps), cum, F.out_stats(), m))
    return N0, steps

def fmt(xs): return f"{min(xs)}/{statistics.median(xs):g}/{max(xs)}"

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    fams = []
    for (n, w, f) in ((3, 2, 'adv_3_2_0.json'), (3, 3, 'adv_3_3_0.json'), (4, 2, 'adv_4_2_0.json')):
        fams.append((f'masked({n},{w})', json.load(open(os.path.join(here, f)))))
    for (n, w) in ((2, 2), (2, 3), (3, 2), (3, 3), (4, 2)):
        fams.append((f'plain({n},{w})', plain(n, w)))
    for name, c in fams:
        n, w = c['n'], c['w']; F = Fam(c)
        print(f"== {name} V={F.V} gates={len(c['gates'])} N={F.N()} 2w={2*w}")
        t = table(F)
        key = list(range((n - 1) * w, n * w))
        for lab, idx in (('all vars', range(F.V)), (f'designated key {n-1}', key)):
            print(f"  [{lab}] best loss per var min/med/max:", "  ".join(f"{m}={fmt([t[m][x] for x in idx])}" for m in t))
        print("  per-var (const,reader,any):", " ".join(f"{x}:{t['const'][x]},{t['reader'][x]},{t['any'][x]}" for x in range(F.V)))
        for gl, vs in ((f'key{n-1}', key), ('all', range(F.V))):
            for mode in ('reader', 'any'):
                N0, steps = greedy(c, vs, mode)
                print(f"  greedy[{gl},{mode}] cum loss/step:", [s[1] for s in steps[1:]], f"avg/var={steps[-1][1]/len(steps[1:]):.2f}",
                      "| out (nontriv,distinct) after k:", [s[2] for s in steps])
