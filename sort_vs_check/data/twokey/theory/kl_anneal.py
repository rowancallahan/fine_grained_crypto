"""kl_anneal: anneal sorter FAMILIES (circuit gate-class sets) to minimise max_{j,c} of the D-drop (or Phi-drop).
Moves keep every output function exact: change gate G to a random new function op(a,b); each direct reader h of G is re-expressed
exactly (same function as before) from other earlier wires; reject if impossible.  Also: add/remove spare gates (uncapped mode).
usage: python3 kl_anneal.py n w mode(D|Phi) cap(0=none) seconds seed [start]   start in nat|mach|new (default: best available)"""
import sys, os, json, time, random, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P
from phi_lib import gf2_rank, asint

OPS = [(a,b,c,d) for a in (0,1) for b in (0,1) for c in (0,1) for d in (0,1)]
NONTRIV = [o for o in OPS if o not in [(0,0,0,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(0,1,0,1),(1,0,1,0)]]

def apply(op, A, B): return np.array(op, dtype=np.uint8)[2*A+B]

class Ctx:
    def __init__(s, n, w):
        s.n, s.w = n, w; s.V = n*w
        idx = np.arange(1 << s.V, dtype=np.int64)
        s.sel = {}
        for j in range(w):
            for c in (0, 1):
                m = np.ones(1 << s.V, dtype=bool)
                for i in range(n): m &= (((idx >> (s.V-1-(i*w+j))) & 1) == c)
                s.sel[(j, c)] = np.nonzero(m)[0]
        rng = np.random.RandomState(1); s.S = rng.randint(0, 1 << s.V, size=256)

def D_drops(ctx, cols):
    """cols: all wire tables (inputs first). returns (D, {(j,c):drop})."""
    seen = set(); vec = [asint(np.ones_like(cols[0]))]
    for t in cols:
        k = P.nkey(t)
        if k in seen: continue
        seen.add(k); vec.append(asint(t))
    D = gf2_rank(vec) - 1 - ctx.V
    out = {}
    for key, sel in ctx.sel.items():
        seen = set(); v2 = [asint(np.ones(len(sel), dtype=np.uint8))]
        for t in cols:
            r = t[sel]; k = P.nkey(r)
            if k in seen: continue
            seen.add(k); v2.append(asint(r))
        out[key] = D - (gf2_rank(v2) - 1 - (ctx.V - ctx.n))
    return D, out

def Phi_drops(c):
    b, ds = P.all_drops(c)
    return b['Phi'], {(r['j'], r['c']): r['drop'] for r in ds}

def score(ctx, c, cols, mode):
    if mode == 'D': base, d = D_drops(ctx, cols)
    else: base, d = Phi_drops(c)
    v = sorted(d.values(), reverse=True)
    return v[0], sum(v), base, d

def find_repl(ctx, cols, sig, h, target, rng, forbid=None, tries=1):
    """list of (a,b,op) among wires < h computing exactly `target` (full table)."""
    W = h
    f = target[ctx.S].astype(bool)
    ia, ib = np.triu_indices(W, 1)
    A = sig[:W][ia]; B = sig[:W][ib]
    ok = np.ones(len(ia), dtype=bool); opbits = []
    for va in (0, 1):
        for vb in (0, 1):
            R = ((A == bool(va)) & (B == bool(vb)))
            one = (R & f).any(1); zero = (R & ~f).any(1)
            ok &= ~(one & zero); opbits.append(one)
    cand = np.nonzero(ok)[0]
    rng.shuffle(cand)
    res = []
    for k in cand[:40]:
        op = tuple(int(x[k]) for x in opbits)
        a, b = int(ia[k]), int(ib[k])
        if np.array_equal(apply(op, cols[a], cols[b]), target): res.append((a, b, op))
        if len(res) >= 3: break
    return res

def build_cols(c): return P.evaluate(c)[0]

def mutate(ctx, c, cols, rng):
    V = ctx.V; gates = list(c['gates']); G = len(gates)
    outs = set(c['outputs'])
    r = rng.random()
    cols = list(cols)
    if r < 0.12 and len(gates) > 0:   # remove an unread non-output gate
        read = set()
        for a, b, op in gates:
            read.add(a); read.add(b)
        cand = [gi for gi in range(G) if V+gi not in read and V+gi not in outs]
        if not cand: return None
        gi = rng.choice(cand); W = V+gi
        mp = lambda x: x if x < W else x-1
        ng = [(mp(a) if a >= 0 else a, mp(b) if b >= 0 else b, op) for k, (a, b, op) in enumerate(gates) if k != gi]
        nc = dict(c); nc['gates'] = ng; nc['outputs'] = [mp(o) for o in c['outputs']]
        nc2 = nc; return nc2, cols[:W]+cols[W+1:]
    if r < 0.24:   # add a spare gate (appended), random op of two wires
        a, b = rng.sample(range(len(cols)), 2); op = rng.choice(NONTRIV)
        nc = dict(c); nc['gates'] = gates+[(a, b, op)]
        return nc, cols+[apply(op, cols[a], cols[b])]
    # change gate function
    cand = [gi for gi in range(G) if V+gi not in outs]
    if not cand: return None
    gi = rng.choice(cand); Wg = V+gi
    a, b = rng.sample(range(Wg), 2) if Wg >= 2 else (0, 0)
    op = rng.choice(NONTRIV); t = apply(op, cols[a], cols[b])
    if P.nkey(t) == P.nkey(cols[Wg]): return None
    cols[Wg] = t; gates[gi] = (a, b, op)
    sig = np.array([x[ctx.S] for x in cols], dtype=bool)
    old = c_cols_old = None
    # readers: re-express exactly their OLD function; need old tables
    return gates, cols, Wg, sig

def step(ctx, c, cols, rng):
    m = mutate(ctx, c, cols, rng)
    if m is None: return None
    if isinstance(m[0], dict): return m
    gates, ncols, Wg, sig = m
    V = ctx.V; ocols = cols
    for h in range(Wg+1, len(ncols)):
        a, b, op = gates[h-V]
        if a == Wg or b == Wg:
            rep = find_repl(ctx, ncols, sig, h, ocols[h], rng)
            if not rep: return None
            a, b, op = rng.choice(rep); gates[h-V] = (a, b, op)
        ncols[h] = ocols[h]; sig[h] = ocols[h][ctx.S].astype(bool)
    nc = dict(c); nc['gates'] = gates
    return nc, ncols

def safe_ok(c):
    try: return P.sort_ok(c)
    except Exception: return False

def load_starts(n, w):
    import phi_run
    out = []
    for name, d in phi_run.fams(n*w if n*w>15 else 15):
        if d['n'] == n and d['w'] == w:
            try: out.append((name, P.norm_circ(d)))
            except Exception: pass
    return out

def anneal(n, w, mode, cap, secs, seed, start):
    rng = random.Random(seed); ctx = Ctx(n, w)
    starts = [(nm, c) for nm, c in load_starts(n, w) if safe_ok(c)]
    pick = [x for x in starts if start in x[0]] or starts
    nm, c = rng.choice(pick) if start != 'all' else rng.choice(pick)
    cols = build_cols(c)
    cur = score(ctx, c, cols, mode); best = (cur[0], cur[1], nm, c)
    t0 = time.time(); T0 = 1.0; it = acc = 0
    while time.time()-t0 < secs:
        it += 1
        T = T0*(1-(time.time()-t0)/secs)+0.05
        res = step(ctx, c, cols, rng)
        if res is None: continue
        nc, ncols = res
        if cap and len(nc['gates']) > cap: continue
        sc = score(ctx, nc, ncols, mode)
        d = (sc[0]-cur[0])*3 + (sc[1]-cur[1])*0.1
        if d <= 0 or rng.random() < np.exp(-d/T):
            c, cols, cur = nc, ncols, sc; acc += 1
            if (cur[0], cur[1]) < best[:2]: best = (cur[0], cur[1], nm, c); 
    return best, cur, it, acc, starts and [x[0] for x in pick][:3]

if __name__ == '__main__':
    n, w, mode, cap, secs, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    start = sys.argv[7] if len(sys.argv) > 7 else 'all'
    best, cur, it, acc, pk = anneal(n, w, mode, cap, secs, seed, start)
    c = best[3]; assert P.sort_ok(c)
    print(f"RESULT n={n} w={w} mode={mode} cap={cap} seed={seed} start={best[2]} maxdrop={best[0]} sumdrops={best[1]} gates={len(c['gates'])} 4n-6={4*n-6} iters={it} acc={acc}", flush=True)
    json.dump({'n': n, 'w': w, 'gates': [[a, b, list(o)] for a, b, o in c['gates']], 'outputs': c['outputs'], 'maxdrop': best[0]},
              open(f"/tmp/claude-0/s/485910380405/scratchpad/kl_{n}{w}_{mode}_{cap}_{seed}.json", 'w'))
