"""phi_lib: independent implementation of Phi (counting.md M7) and its layer-restriction drop.
Circuit (normalised): dict n, w, gates=[(a, b, op4)], outputs (key-major, MSB first); wire v<V = input i*w+j (key i, bit j, j=0 MSB);
gate g is wire V+g; a/b = -1 means constant 0; op4 index 2*va+vb.  Loaders accept the repo's formats:
  [op4, a, b] (kf / newupper / keyfix / cell33 / keystep)  and  [a, b, op4] (machine/, experiments/).
Classes are truth tables up to complement on the (sub)cube; trivial = constant, free inputs.
Phi(S)   = |nontrivial output classes| + rank_GF2( span(1, inputs, non-output classes) ) - 1 - m   (m = #free input variables)
Image under Z(j,c): evaluate the SAME circuit on the subcube layer j := c; outputs = the outputs of the OTHER layers (residual sorter).
"""
import json, os, sys
import numpy as np

def norm_circ(d):
    n, w = d['n'], d['w']; g2 = []
    for g in d['gates']:
        if isinstance(g[0], (list, tuple)): op, a, b = g
        else: a, b, op = g
        g2.append((int(a), int(b), tuple(int(x) for x in op)))
    return {'n': n, 'w': w, 'gates': g2, 'outputs': list(d['outputs'])}

def evaluate(c, fixed=None):
    """returns (cols list over all wires, m) on the subcube where `fixed` (var->bit) is imposed; free vars keep their MSB-first order."""
    n, w = c['n'], c['w']; V = n * w; fixed = fixed or {}
    free = [v for v in range(V) if v not in fixed]; m = len(free)
    idx = np.arange(1 << m, dtype=np.int64); cols = []
    pos = {v: i for i, v in enumerate(free)}
    for v in range(V):
        if v in fixed: cols.append(np.full(1 << m, fixed[v], dtype=np.uint8))
        else: cols.append(((idx >> (m - 1 - pos[v])) & 1).astype(np.uint8))
    Z = np.zeros(1 << m, dtype=np.uint8)
    for a, b, op in c['gates']:
        A = Z if a < 0 else cols[a]; B = Z if b < 0 else cols[b]
        t = np.array(op, dtype=np.uint8)[2 * A + B]
        cols.append(t)
    return cols, m, free

def sort_ok(c, cols=None):
    n, w = c['n'], c['w']; V = n * w
    cols = cols or evaluate(c)[0]
    idx = np.arange(1 << V, dtype=np.int64)
    keys = np.stack([(idx >> ((n - 1 - i) * w)) & ((1 << w) - 1) for i in range(n)]); keys.sort(axis=0)
    for i in range(n):
        for j in range(w):
            if not np.array_equal(cols[c['outputs'][i * w + j]], ((keys[i] >> (w - 1 - j)) & 1).astype(np.uint8)): return False
    return True

def nkey(t): return (t ^ 1).tobytes() if t[0] else t.tobytes()

def asint(t): return int.from_bytes(np.packbits(t).tobytes(), 'big')

def gf2_rank(vecs):
    basis = {}
    for v in vecs:
        while v:
            h = v.bit_length()
            b = basis.get(h)
            if b is None: basis[h] = v; break
            v ^= b
    return len(basis)

def span_dim(arrs, m):
    ones = np.ones(1 << m, dtype=np.uint8)
    return gf2_rank([asint(ones)] + [asint(a) for a in arrs])

def phi_info(c, fixed=None, out_wires=None, cols=None):
    """Phi of the family given by all gate wires of c on the subcube `fixed`; Out = classes of out_wires (default all circuit outputs).
    returns dict: Phi, nout, rank_no, N (all nontrivial classes), m, and the non-output class tables (for kernel computations)."""
    V = c['n'] * c['w']
    if cols is None: cols, m, free = evaluate(c, fixed)
    else: m = cols[0].shape[0].bit_length() - 1
    out_wires = c['outputs'] if out_wires is None else out_wires
    triv = {nkey(np.zeros_like(cols[0]))} | {nkey(cols[v]) for v in range(V)}
    out_cls = {nkey(cols[o]) for o in out_wires} - triv
    seen = set(); nonout = []; allcls = set()
    for g in range(V, len(cols)):
        k = nkey(cols[g])
        if k in triv: continue
        allcls.add(k)
        if k in out_cls or k in seen: continue
        seen.add(k); nonout.append(cols[g])
    free_in = [cols[v] for v in range(V) if cols[v].min() != cols[v].max()]
    rk = span_dim(free_in + nonout, m) - 1 - m
    return dict(Phi=len(out_cls) + rk, nout=len(out_cls), rank_no=rk, N=len(allcls | out_cls), m=m, nonout=nonout, free_in=free_in)

def layer(c, j): return [i * c['w'] + j for i in range(c['n'])]

def layer_drop(c, j, cc, base=None):
    """Z(j,cc): fix layer j := cc.  Returns dict with Phi(S), Phi(image) w.r.t. residual outputs, drop, rl_noout, bound n+rl, slack."""
    n, w = c['n'], c['w']; V = n * w
    if base is None: base = phi_info(c)
    fixed = {v: cc for v in layer(c, j)}
    cols, m, free = evaluate(c, fixed)
    outs = [c['outputs'][i * w + jj] for i in range(n) for jj in range(w) if jj != j]
    img = phi_info(c, fixed, outs, cols)
    # kernel dimension of the restriction on U_no(S): dim U_no - dim pi(U_no); pi(U_no) = span(1, free inputs, pi(non-output wires of S))
    full_cols = base['_cols']
    pi_nonout = [cols[g] for g in base['_nonout_wires']]
    dimU = base['rank_no'] + 1 + V
    dimpi = span_dim([cols[v] for v in free] + pi_nonout, m)
    rl = dimU - dimpi - n          # kernel minus the n fixed-variable elements
    drop = base['Phi'] - img['Phi']
    return dict(j=j, c=cc, Phi=base['Phi'], PhiImg=img['Phi'], drop=drop, rl=rl, bound=n + rl, slack=drop - (n + rl),
                imgN=img['N'], imgrank=img['rank_no'], imgout=img['nout'])

def phi_full(c):
    """base info plus bookkeeping needed by layer_drop"""
    cols, m, free = evaluate(c)
    V = c['n'] * c['w']
    b = phi_info(c, None, None, cols)
    triv = {nkey(np.zeros_like(cols[0]))} | {nkey(cols[v]) for v in range(V)}
    out_cls = {nkey(cols[o]) for o in c['outputs']} - triv
    seen = set(); nw = []
    for g in range(V, len(cols)):
        k = nkey(cols[g])
        if k in triv or k in out_cls or k in seen: continue
        seen.add(k); nw.append(g)
    b['_cols'] = cols; b['_nonout_wires'] = nw
    return b

def all_drops(c, base=None):
    base = base or phi_full(c)
    return base, [layer_drop(c, j, cc, base) for j in range(c['w']) for cc in (0, 1)]

if __name__ == '__main__':
    d = norm_circ(json.load(open(sys.argv[1])))
    b, ds = all_drops(d)
    print('Phi', b['Phi'], 'N', b['N'])
    for r in ds: print(r)
