"""Bottom-peel kill counter for stored 3-key sorter families.

Usage:  python3 -I bottom_kill.py [--group NAME] [--beam B] [--exh-limit E] [files...]
Own loader (does not import anything from data/astra or data/external).

Conventions (checked against data/keyfix/kf.py):
  circuit = {n, w, gates=[[op4,a,b],..], outputs=[wires]}; wires 0..V-1 are inputs, V+t is gate t,
  a/b == -1 is constant 0.  op4 = (f00,f01,f10,f11), value = op4[2*A+B].
  input variable v = key*w + bit, bit 0 = TOP (MSB), bit w-1 = BOTTOM.  Truth-table index i has
  variable v equal to bit (V-1-v) of i.  outputs are key-major, MSB first, ascending keys.
N(S) = # distinct nontrivial gate functions up to complement (trivial = const, +-input literal).

Bottom peel: substitute the three bottom variables one after another; each by 0, 1, u or NOT u with u
a wire of the CURRENT (already rewritten) circuit whose syntactic input-cone does not contain the variable.
Exhaustive when the circuit is small (all 6 orders, all candidates, candidates deduplicated by
(function, cone restricted to bottom variables)); otherwise beam search (reported as NOT exhaustive).
"""
import sys, os, json, glob, itertools, hashlib, time
import numpy as np
sys.setrecursionlimit(1000000)

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.normpath(os.path.join(HERE, '..'))


def load(path):
    try:
        c = json.load(open(path))
    except Exception:
        return None
    if not isinstance(c, dict) or 'gates' not in c or c.get('n') is None or c.get('w') is None:
        return None
    if not isinstance(c['gates'], list) or not all(isinstance(g, list) and len(g) == 3 for g in c['gates']):
        return None
    try:
        c['gates'] = [(tuple(op), a, b) for op, a, b in c['gates']]
        assert all(len(op) == 4 and all(isinstance(t, int) for t in (a, b)) for op, a, b in c['gates'])
    except Exception:
        return None
    c['outputs'] = c.get('outputs') or []
    return c


class Ctx:
    def __init__(self, n, w):
        self.n, self.w = n, w
        self.V = V = n * w
        self.M = 1 << V
        self.F = (1 << self.M) - 1
        self.X = []
        for v in range(V):
            blk = 1 << (V - 1 - v)
            unit = ((1 << blk) - 1) << blk
            rep = self.F // ((1 << (2 * blk)) - 1)
            self.X.append(unit * rep)
        self.triv = {self.norm(0)} | {self.norm(x) for x in self.X}

    def norm(self, v):
        return v ^ self.F if v & 1 else v

    def ev(self, op, A, B):
        F = self.F
        f00, f01, f10, f11 = op
        r = 0
        if f00 or f01:
            nA = A ^ F
            if f00: r |= nA & (B ^ F)
            if f01: r |= nA & B
        if f10 or f11:
            if f10: r |= A & (B ^ F)
            if f11: r |= A & B
        return r

    def analyze(self, gates):
        """returns vals, cone, order (topological over gate wires)"""
        V, G = self.V, len(gates)
        vals = list(self.X) + [0] * G + [0]       # sentinel at -1 = const 0
        cone = [1 << v for v in range(V)] + [0] * G + [0]
        st = [0] * G
        order = []
        for root in range(G):
            if st[root]: continue
            stack = [root]
            while stack:
                g = stack[-1]
                if st[g] == 0:
                    st[g] = 1
                    _, a, b = gates[g]
                    if a >= V and st[a - V] == 0: stack.append(a - V)
                    if b >= V and st[b - V] == 0: stack.append(b - V)
                elif st[g] == 1:
                    op, a, b = gates[g]
                    vals[V + g] = self.ev(op, vals[a], vals[b])
                    cone[V + g] = cone[a] | cone[b]
                    st[g] = 2
                    order.append(g)
                    stack.pop()
                else:
                    stack.pop()
        return vals, cone, order

    def nkeys(self, vals, V, G):
        return {self.norm(vals[V + g]) for g in range(G)} - self.triv

    def N(self, gates):
        vals, _, _ = self.analyze(gates)
        return len(self.nkeys(vals, self.V, len(gates)))


def fold(op, which, neg):
    f00, f01, f10, f11 = op
    if not neg: return op
    if which == 0: return (f10, f11, f00, f01)
    return (f01, f00, f11, f10)


def subst(gates, b, u, neg):
    """rewrite every reader of input b to read wire u (u = -1: constant 0) with optional negation"""
    out = []
    for op, x, y in gates:
        if x == b:
            op = fold(op, 0, neg); x = u
        if y == b:
            op = fold(op, 1, neg); y = u
        out.append((op, x, y))
    return out


class Searcher:
    def __init__(self, c, ctx):
        self.c, self.ctx = c, ctx
        self.V = ctx.V
        self.bots = [i * ctx.w + ctx.w - 1 for i in range(ctx.n)]
        self.evals = 0

    def candidates(self, gates, vals, cone, dead, b, botmask):
        """list of (u, neg).  deduplicated by (function, cone & botmask)."""
        ctx = self.ctx; V = self.V; F = ctx.F
        res = [(-1, 0), (-1, 1)]
        seen = set()
        for w in range(V + len(gates)):
            if w < V and w in dead: continue
            if w == b: continue
            if (cone[w] >> b) & 1: continue
            v = vals[w]
            if v == 0 or v == F: continue
            cm = cone[w] & botmask
            for neg in (0, 1):
                key = (v ^ (F if neg else 0), cm)
                if key in seen: continue
                seen.add(key)
                res.append((w, neg))
        return res

    def leaf_best(self, gates, b, dead, vals, cone, order, want_arg=False):
        """exhaustive over the last variable b.  returns (min N', ref)"""
        ctx = self.ctx; V = self.V; F = ctx.F; G = len(gates)
        aff = [g for g in order if (cone[V + g] >> b) & 1]
        affset = set(aff)
        U = {ctx.norm(vals[V + g]) for g in range(G) if g not in affset} - ctx.triv
        cands = self.candidates(gates, vals, cone, dead, b, 0)
        best = None
        for (u, neg) in cands:
            self.evals += 1
            if u == -1: bv = F if neg else 0
            else: bv = vals[u] ^ (F if neg else 0)
            nv = {}
            keys = set(U)
            for g in aff:
                op, x, y = gates[g]
                A = bv if x == b else nv.get(x, vals[x])
                B = bv if y == b else nv.get(y, vals[y])
                r = ctx.ev(op, A, B)
                nv[V + g] = r
                keys.add(ctx.norm(r))
            keys -= ctx.triv
            n = len(keys)
            if best is None or n < best[0]:
                best = (n, (u, neg))
        return best

    def exh(self, st, perm, lev, best):
        ctx = self.ctx; V = self.V
        gates, vals, cone, order, dead, subs = st
        b = perm[lev]
        if lev == 2:
            r = self.leaf_best(gates, b, dead, vals, cone, order)
            if r[0] < best[0]: best = (r[0], subs + [(b,) + r[1]])
            return best
        botmask = 0
        for x in perm[lev + 1:]: botmask |= 1 << x
        for (u, neg) in self.candidates(gates, vals, cone, dead, b, botmask):
            g2 = subst(gates, b, u, neg)
            v2, c2, o2 = ctx.analyze(g2)
            best = self.exh((g2, v2, c2, o2, dead | {b}, subs + [(b, u, neg)]), perm, lev + 1, best)
        return best

    def run(self, mode, beam=20, perm_limit=None):
        """returns dict: bestN, best_subs (list of (var,u,neg)) over orders"""
        ctx = self.ctx; V = self.V
        gates0 = self.c['gates']
        vals0, cone0, order0 = ctx.analyze(gates0)
        N0 = len(ctx.nkeys(vals0, V, len(gates0)))
        best = (N0 + 1, None)
        for perm in itertools.permutations(self.bots):
            b1, b2, b3 = perm
            # level 1 states
            lvl = [(gates0, vals0, cone0, order0, frozenset(), [])]
            for lev, b in enumerate((b1, b2)):
                rest = [x for x in perm[lev + 1:]]
                botmask = 0
                for x in rest: botmask |= 1 << x
                if mode == 'beam':
                    new = []
                    for si, (gates, vals, cone, order, dead, subs) in enumerate(lvl):
                        for (u, neg) in self.candidates(gates, vals, cone, dead, b, botmask):
                            g2 = subst(gates, b, u, neg)
                            v2, c2, o2 = ctx.analyze(g2)
                            new.append((len(ctx.nkeys(v2, V, len(g2))), si, u, neg))   # lazy (memory)
                    new.sort(key=lambda t: t[0])
                    nl = []
                    for (score, si, u, neg) in new[:beam]:
                        gates, vals, cone, order, dead, subs = lvl[si]
                        g2 = subst(gates, b, u, neg)
                        v2, c2, o2 = ctx.analyze(g2)
                        nl.append((g2, v2, c2, o2, dead | {b}, subs + [(b, u, neg)]))
                    lvl = nl
                else:
                    break
            if mode == 'beam':
                for (gates, vals, cone, order, dead, subs) in lvl:
                    r = self.leaf_best(gates, b3, dead, vals, cone, order)
                    if r[0] < best[0]:
                        best = (r[0], subs + [(b3,) + r[1]])
            else:
                st = (gates0, vals0, cone0, order0, frozenset(), [])
                best = self.exh(st, perm, 0, best)
        return N0, best


def constants_only(c, ctx):
    V = ctx.V; bots = [i * ctx.w + ctx.w - 1 for i in range(ctx.n)]
    best = None
    for vals_ in itertools.product((0, 1), repeat=len(bots)):
        g = c['gates']
        for b, k in zip(bots, vals_): g = subst(g, b, -1, k)
        n = ctx.N(g)
        if best is None or n < best[0]: best = (n, vals_)
    return best


def restrict_kill(c, ctx, N0, fixed, vals=None):
    """N(S) - N(S | fixed vars), fixed = {var: bit}; functions as functions of the remaining inputs"""
    V = ctx.V
    idx = np.array([i for i in range(ctx.M) if all(((i >> (V - 1 - t)) & 1) == bt for t, bt in fixed.items())])
    nb = max(ctx.M // 8, 1)
    if vals is None: vals, _, _ = ctx.analyze(c['gates'])

    def key(v):
        arr = np.unpackbits(np.frombuffer(v.to_bytes(nb, 'little'), dtype=np.uint8), bitorder='little')[idx]
        return np.packbits(arr ^ arr[0]).tobytes()
    triv = {key(0)} | {key(ctx.X[v]) for v in range(V) if v not in fixed}
    ks = {key(vals[V + g]) for g in range(len(c['gates']))} - triv
    return N0 - len(ks), len(ks)


def top_kill(c, ctx, N0):
    tops = {i * ctx.w: 0 for i in range(ctx.n)}
    return restrict_kill(c, ctx, N0, tops)


def top1_min(c, ctx, N0):
    vals, _, _ = ctx.analyze(c['gates'])
    return min(restrict_kill(c, ctx, N0, {i * ctx.w: bt}, vals)[0] for i in range(ctx.n) for bt in (0, 1))


def sorter_info(c, ctx, vals=None):
    """(is_full_sorter, declared outputs count, upper-independent)"""
    V, w, n = ctx.V, ctx.w, ctx.n
    outs = c['outputs']
    if len(outs) != n * w: return False, len(outs)
    if vals is None: vals, _, _ = ctx.analyze(c['gates'])
    M = ctx.M
    idx = np.arange(M)
    keys = np.stack([(idx >> ((n - 1 - i) * w)) & ((1 << w) - 1) for i in range(n)])
    keys.sort(axis=0)
    for i in range(n):
        for j in range(w):
            want = ((keys[i] >> (w - 1 - j)) & 1).astype(np.uint8)
            want_int = int.from_bytes(np.packbits(want, bitorder='little').tobytes(), 'little')
            if vals[outs[i * w + j]] != want_int: return False, len(outs)
    return True, len(outs)


def upper_check(c, ctx, subs):
    """after substitution, do the upper 3(w-1) outputs sort the prefixes (all inputs)? and do upper outputs
    of the ORIGINAL depend on bottom vars?"""
    V, w, n = ctx.V, ctx.w, ctx.n
    g = c['gates']
    for (b, u, neg) in subs: g = subst(g, b, u, neg)
    vals, cone, _ = ctx.analyze(g)
    outs = c['outputs']
    idx = np.arange(ctx.M)
    pre = np.stack([(idx >> ((n - 1 - i) * w + 1)) & ((1 << (w - 1)) - 1) for i in range(n)])
    pre.sort(axis=0)
    ok = True
    for i in range(n):
        for j in range(w - 1):
            o = outs[i * w + j]
            if o < V and o in [s[0] for s in subs]: return False
            want = ((pre[i] >> (w - 2 - j)) & 1).astype(np.uint8)
            wi = int.from_bytes(np.packbits(want, bitorder='little').tobytes(), 'little')
            if vals[o] != wi: ok = False
    final_dep = any((cone[V + t] >> b) & 1 for t in range(len(g)) for (b, _, _) in subs)
    return ok and not final_dep


def upper_indep(c, ctx):
    V, w, n = ctx.V, ctx.w, ctx.n
    vals, _, _ = ctx.analyze(c['gates'])
    bots = [i * w + w - 1 for i in range(n)]
    for i in range(n):
        for j in range(w - 1):
            f = vals[c['outputs'][i * w + j]]
            for b in bots:
                blk = 1 << (V - 1 - b)
                m1 = ctx.X[b]
                # f depends on b iff f restricted differs
                lo = f & ~m1 & ctx.F
                hi = (f & m1) >> blk
                if (lo ^ hi) & ~m1 & ctx.F: return False
    return True


def fmt_sub(c, ctx, subs):
    V, w = ctx.V, ctx.w
    def nm(w_):
        if w_ == -1: return '0'
        if w_ < V: return 'x%d.%d' % (w_ // w, w_ % w)
        return 'g%d' % (w_ - V)
    parts = []
    for (b, u, neg) in subs:
        if u == -1: r = '1' if neg else '0'
        else: r = ('~' if neg else '') + nm(u)
        parts.append('x%d.%d:=%s' % (b // w, b % w, r))
    return '; '.join(parts)


def analyze_file(path, exh_limit=60, beam=20, tag=None):
    c = load(path)
    if c is None or c['n'] != 3 or c['w'] < 2 or c['w'] > 3: return None
    ctx = Ctx(c['n'], c['w'])
    G = len(c['gates'])
    vals, _, _ = ctx.analyze(c['gates'])
    N0 = len(ctx.nkeys(vals, ctx.V, G))
    isS, nout = sorter_info(c, ctx, vals)
    t0 = time.time()
    tk, Nr = top_kill(c, ctx, N0)
    cb = constants_only(c, ctx)
    s = Searcher(c, ctx)
    mode = 'exh' if G <= exh_limit else 'beam'
    _, (nb, subs) = s.run(mode, beam=beam)
    res = dict(file=os.path.relpath(path, DATA), n=3, w=c['w'], gates=G, N=N0, sorter=isS, nout=nout,
               top_kill=tk, top_tight=tk <= 7, top1_min=top1_min(c, ctx, N0), bot_kill=N0 - nb, bot_N=nb,
               const_kill=N0 - cb[0], const_assign=''.join(map(str, cb[1])), mode=mode,
               subs=fmt_sub(c, ctx, subs), secs=round(time.time() - t0, 1))
    if isS:
        res['upper_indep'] = upper_indep(c, ctx)
        res['upper_sorts_prefix'] = upper_check(c, ctx, subs)
    else:
        res['upper_indep'] = res['upper_sorts_prefix'] = None
    res['kill_cond'] = bool(res['top_tight'] and res['bot_kill'] <= 7)
    return res


GROUPS = {
    'cell33': ['cell33/**/*.json'],
    'isomask': ['isomask*/**/*.json'],
    'misc': ['keyfix/*.json', 'keystep/*.json', 'layermenu/*.json', 'doubling/*.json',
             'nand/keykill/out/*.json', 'machine/circuits/sort_3_[23].json',
             'keyfix/phik2_best/*.json', 'keyfix/phik2_out/*.json', 'keyfix/adv_phi_out/*.json'],
}


def collect(group):
    files = []
    for pat in GROUPS[group]:
        files += glob.glob(os.path.join(DATA, pat), recursive=True)
    return sorted(set(files))


def _work(args):
    path, exh, beam = args
    try:
        return analyze_file(path, exh, beam)
    except Exception as e:  # report, do not hide
        return dict(file=os.path.relpath(path, DATA), error=repr(e))


if __name__ == '__main__':
    import argparse, multiprocessing as mp, threading
    ap = argparse.ArgumentParser()
    ap.add_argument('--group', action='append')
    ap.add_argument('--beam', type=int, default=40)
    ap.add_argument('--exh-limit', type=int, default=150)
    ap.add_argument('--out', default=None)
    ap.add_argument('--md', default=None, help='jsonl results -> write markdown table to stdout and exit')
    ap.add_argument('--skip-done', default=None)
    ap.add_argument('--maxgates', type=int, default=100000)
    ap.add_argument('files', nargs='*')
    a = ap.parse_args()
    if a.md:
        rows = [json.loads(l) for l in open(a.md)]
        rows.sort(key=lambda r: (r['w'], r['file']))
        print('| file | w | gates | N | sorter | top kill (3 tops:=0) | min 1-top kill | top-tight | bottom kill | consts only | search | best substitution |')
        print('|---|---|---|---|---|---|---|---|---|---|---|---|')
        for r in rows:
            d = ' (+%d identical copies)' % len(r['dups']) if r['dups'] else ''
            print('| %s%s | %d | %d | %d | %s | %d | %d | %s | %s%d | %d (%s) | %s | %s |' % (
                r['file'], d, r['w'], r['gates'], r['N'], 'yes' if r['sorter'] else 'no (%d outs)' % r['nout'],
                r['top_kill'], r['top1_min'], 'YES' if r['top_tight'] else 'no',
                '>=' if r['mode'] == 'beam' else '', r['bot_kill'], r['const_kill'], r['const_assign'],
                'exhaustive' if r['mode'] == 'exh' else 'beam', r['subs']))
        sys.exit(0)
    files = list(a.files)
    for g in (a.group or []): files += collect(g)
    # dedupe by content
    seen = {}
    todo = []
    for f in files:
        c = load(f)
        if c is None or c['n'] != 3 or c['w'] < 2 or c['w'] > 3 or len(c['gates']) > a.maxgates: continue
        h = hashlib.sha1(json.dumps([c['w'], c['gates'], c['outputs']]).encode()).hexdigest()
        if h in seen: seen[h].append(os.path.relpath(f, DATA)); continue
        seen[h] = [os.path.relpath(f, DATA)]
        todo.append((f, h))
    if a.skip_done:
        done = set()
        for l in open(a.skip_done):
            r = json.loads(l); done.add(r['file']); done.update(r.get('dups', []))
        todo = [(f, h) for f, h in todo if os.path.relpath(f, DATA) not in done]
    print('files to analyse:', len(todo), file=sys.stderr)
    rows = []
    with mp.Pool(4) as pool:
        for r, (f, h) in zip(pool.imap(_work, [(f, a.exh_limit, a.beam) for f, h in todo]), todo):
            if r is None: continue
            r['dups'] = seen[h][1:]
            rows.append(r)
            print(json.dumps(r), flush=True)
    if a.out:
        json.dump(rows, open(a.out, 'w'), indent=1)
