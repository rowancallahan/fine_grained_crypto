"""thin_lib: top-layer peel, Sym2/KSet/first-non-symmetric gate/Masked on truth tables (two-key sorter families).
Tables are over the full 2^(2w) cube (row bit V-1-v = variable v; key0 = vars 0..w-1, key1 = w..2w-1).  x = var 0, y = var w."""
import sys, os, json, glob, random
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import layerclass_lib as L
from layerclass_lib import norm, Ctx, evaluate, find_outputs, targets

FAMS = os.path.join(HERE, 'thin_fams275.json')

def build_fams():
    """the 275 valid families of layerclass_run.py (same construction), cached in thin_fams275.json"""
    if os.path.exists(FAMS): return json.load(open(FAMS))
    TK = os.environ.get('TK', '/tmp/claude-0/s/747635350021/scratchpad/tk/sort_vs_check/data/twokey')
    sys.path.insert(0, TK); import tk as TKM
    src = open(os.path.join(HERE, 'layerclass_run.py')).read()
    pre = src.split("print('candidate families'")[0]
    pre = pre.replace("c = int(sys.argv[1]) if len(sys.argv) > 1 else 0", "c = 0")
    g = {'__file__': os.path.join(HERE, 'layerclass_run.py'), '__name__': 'x'}
    exec(compile(pre, 'run', 'exec'), g)
    fams = g['fams']; ctxs = {}; good = []
    for fm in fams:
        w = fm['w']; ctx = ctxs.setdefault(w, Ctx(w))
        try:
            cols = evaluate(ctx, fm['gates']); outs = find_outputs(ctx, cols)
        except Exception: continue
        if any(o is None for o in outs): continue
        good.append({'name': fm['name'], 'w': w, 'gates': [[a, b, list(op)] for a, b, op in fm['gates']]})
    json.dump(good, open(FAMS, 'w'))
    return good

def gl(f): return [(a, b, tuple(op)) for a, b, op in f['gates']]

# ---- circuit variants -------------------------------------------------------------------------
def swap_keys(w, gates):
    V = 2 * w; m = lambda v: (v + w) % V if v < V else v
    return [(m(a), m(b), op) for a, b, op in gates]
def dual(w, gates):
    """z -> not z : every gate g becomes g(not z). Done by flipping the op argument that reads an input atom."""
    V = 2 * w; out = []
    for a, b, op in gates:
        o = list(op)
        # op index k = 2*A+B
        if a < V: o = [o[(1 - (k >> 1)) * 2 + (k & 1)] for k in range(4)]
        if b < V: o = [o[(k >> 1) * 2 + (1 - (k & 1))] for k in range(4)]
        out.append((a, b, tuple(o)))
    return out
def variants(w, gates):
    r = {'id': gates, 'swap': swap_keys(w, gates)}
    r['dual'] = dual(w, gates); r['swapdual'] = dual(w, r['swap'])
    return r

# ---- table helpers -----------------------------------------------------------------------------
class T:
    def __init__(s, w):
        s.w = w; s.ctx = c = Ctx(w); s.V = c.V; s.R = c.R; s.r = c.r
        s.zero = np.zeros(c.R, np.uint8)
        s.lits = {}
        for v in range(c.V):
            s.lits[norm(c.var[v])] = v
        s.zk = norm(s.zero)
    def bit(s, v): return 1 << (s.V - 1 - v)
    def fix(s, f, vs, c=0):
        m = 0
        for v in vs: m |= s.bit(v)
        return f[(s.r & ~m) | (m if c else 0)]
    def triv(s, f):
        k = norm(f); return k == s.zk or k in s.lits
    def dep(s, f, v): return s.ctx.depends(f, v)
    def supp(s, f): return [v for v in range(s.V) if s.dep(f, v)]
    def swapidx(s, x, y):
        bx, by = s.bit(x), s.bit(y)
        dif = (((s.r & bx) != 0) != ((s.r & by) != 0))
        return np.where(dif, s.r ^ bx ^ by, s.r)
    def sym2(s, f, x, y): return bool(np.array_equal(f[s.swapidx(x, y)], f))

def classes(t, F):
    """norm -> list of gate idx (nontrivial classes), in first-occurrence order"""
    d = {}
    for i, f in enumerate(F):
        if t.triv(f): continue
        d.setdefault(norm(f), []).append(i)
    return d

def peel_kill(t, F, vs):
    """dead classes under fixing vs := 0: returns (N, N', dead list of (rep gate idx, kind, survivor-ambiguous))"""
    cl = classes(t, F); reps = {n: ix[0] for n, ix in cl.items()}
    img = {n: t.fix(F[i], vs) for n, i in reps.items()}
    groups = {}
    for n in cl:
        k = norm(img[n]); groups.setdefault(k, []).append(n)
    dead = []
    for k, g in groups.items():
        if t.triv(img[g[0]]):
            for n in g: dead.append((reps[n], 'triv', False))
        else:
            fixed = [n for n in g if np.array_equal(img[n], F[reps[n]]) or np.array_equal(img[n], F[reps[n]] ^ 1)]
            s0 = fixed[0] if fixed else g[0]
            for n in g:
                if n != s0: dead.append((reps[n], 'merge', not fixed))
    Np = len({norm(t.fix(f, vs)) for f in F if not t.triv(t.fix(f, vs))})
    assert len(cl) - Np == len(dead), (len(cl), Np, len(dead))
    return len(cl), Np, dead

# ---- Masked ------------------------------------------------------------------------------------
def thru(t, g, f, tp):
    """f z = K (g z) (z with tp := 0)"""
    key = g.astype(np.int64) * t.R + (t.r & ~t.bit(tp))
    # f constant on each key
    order = np.argsort(key, kind='stable'); ks = key[order]; fs = f[order]
    brk = np.concatenate(([True], ks[1:] != ks[:-1]))
    grp = np.cumsum(brk) - 1
    mn = np.minimum.reduceat(fs, np.flatnonzero(brk)); mx = np.maximum.reduceat(fs, np.flatnonzero(brk))
    return bool(np.all(mn == mx))

def masked(t, Sp, tp, c=0):
    """Mask.Masked tp c (set of tables Sp).  Returns list of witnesses (g index, h description, optype)"""
    ctx = t.ctx
    Sp_n = [f for f in Sp]
    nontriv = [i for i, f in enumerate(Sp_n) if not t.triv(f)]
    wires = []   # (name, table) indep of tp
    wires.append(('c0', t.zero)); wires.append(('c1', t.zero ^ 1))
    for v in range(t.V):
        if v != tp: wires.append(('x%d' % v, ctx.var[v]))
    for i, f in enumerate(Sp_n):
        if not t.dep(f, tp): wires.append(('S%d' % i, f))
    tpb = ctx.var[tp]
    res = []
    for gi in nontriv:
        g = Sp_n[gi]
        if not t.dep(g, tp): continue
        # g = op(tp, h) for some wire h indep of tp
        ws = []
        for nm, h in wires:
            key = tpb.astype(np.int64) * 2 + h
            ok = True
            for k in range(4):
                sel = g[key == k]
                if sel.size and sel.min() != sel.max(): ok = False; break
            if ok: ws.append(nm)
        if not ws: continue
        if not all(thru(t, g, Sp_n[fi], tp) for fi in nontriv): continue
        gn = norm(g)
        cond1 = all((not t.dep(Sp_n[fi], tp)) or norm(Sp_n[fi]) == gn for fi in nontriv)
        gz = t.fix(g, [tp], c)
        cond2 = not (gz.min() == gz.max())
        if cond1 or cond2:
            # op type: xor-like iff g(t=0) and g(t=1) are complements
            g0 = t.fix(g, [tp], 0); g1 = t.fix(g, [tp], 1)
            typ = 'xor' if np.array_equal(g0, g1 ^ 1) else 'and'
            res.append((gi, ws, typ, cond1, cond2))
    return res
