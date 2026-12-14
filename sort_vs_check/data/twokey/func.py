"""Functional substitutions: layer j := (h, h xor c) i.e. a_j := h xor c, b_j := h xor c where h is a wire of F not depending on a_j, b_j.
Residual variables: all except a_j,b_j. F|rho has h as an extra source.  Two counting conventions:
  A: h (and its complement) is trivial in F|rho (extra source, free)   B: h is an ordinary class (not free)."""
import numpy as np
from tk import *

def depends(c, cols, wire, var):
    V = 2 * c['w']; sh = V - 1 - var; t = cols[wire]
    idx = np.arange(1 << V)
    return bool(np.any(t[idx] != t[idx ^ (1 << sh)]))

def func_kills(c, cols, j, h, cflip, conv='A'):
    """h: wire index or None(for const handled elsewhere)."""
    w = c['w']; V = 2 * w
    surv = [v for v in range(V) if v not in (j, w + j)]; m = len(surv); R = 1 << m
    r = np.arange(R, dtype=np.int64)
    val = {v: (r >> (m - 1 - k)) & 1 for k, v in enumerate(surv)}
    def orig_idx(hv):
        idx = np.zeros(R, dtype=np.int64)
        for v in range(V):
            x = val[v] if v in val else hv
            idx |= x << (V - 1 - v)
        return idx
    # h as function of residual variables (independent of layer j)
    i0 = orig_idx(np.zeros(R, dtype=np.int64)); hv = cols[h][i0].astype(np.int64)
    idx = orig_idx(hv ^ cflip)
    rc = [col[idx] for col in cols]
    free = [rc[v] for v in surv]
    triv = kf.trivset(free); triv.add(norm(np.zeros(R, dtype=np.uint8)))
    if conv == 'A': triv.add(norm(rc[h]))
    N0 = N_of(cols, V)
    N1 = kf.nclasses(rc[V:], triv)
    return N0 - N1, rc

def best_func(c, cols, j, conv='A', verify=True):
    w = c['w']; V = 2 * w; best = (-1, None)
    for h in range(V, V + len(c['gates'])):
        if depends(c, cols, h, j) or depends(c, cols, h, w + j): continue
        for cf in (0, 1):
            k, rc = func_kills(c, cols, j, h, cf, conv)
            if k > best[0]: best = (k, (h, cf))
    return best

def best_const(c, cols, items, j):
    best = (-1, None)
    for it in items:
        if it.get('j') != j: continue
        k = kills(c, cols, it['rho'])
        if k > best[0]: best = (k, it['name'])
    return best

def verify_func(c, cols, j, h, cf):
    """brute force: residual outputs of kept layers equal sort of kept layers' keys (exact)."""
    w = c['w']; V = 2 * w
    k, rc = func_kills(c, cols, j, h, cf)
    kept = [i for i in range(w) if i != j]
    surv = [v for v in range(V) if v not in (j, w + j)]; m = len(surv); R = 1 << m
    r = np.arange(R, dtype=np.int64)
    val = {v: (r >> (m - 1 - kk)) & 1 for kk, v in enumerate(surv)}
    av = np.zeros(R, dtype=np.int64); bv = np.zeros(R, dtype=np.int64)
    for i in kept: av = av * 2 + val[i]; bv = bv * 2 + val[w + i]
    mn = np.minimum(av, bv); mx = np.maximum(av, bv); L = len(kept)
    T = [((mn >> (L - 1 - q)) & 1) for q in range(L)] + [((mx >> (L - 1 - q)) & 1) for q in range(L)]
    outs = [c['outputs'][i] for i in kept] + [c['outputs'][w + i] for i in kept]
    return all(np.array_equal(rc[o], t) for o, t in zip(outs, T))

def report(c, label, items=None):
    cols = eval_circ(c); assert sort_ok(c, cols)
    w = c['w']; items = items or menu(w)
    rows = []
    for j in range(w):
        bc = best_const(c, cols, items, j)
        bA = best_func(c, cols, j, 'A'); bB = best_func(c, cols, j, 'B')
        ok = verify_func(c, cols, j, *bA[1]) if bA[1] else None
        rows.append((j, bc, bA, bB, ok))
    print(f'{label}: gates={len(c["gates"])} N={N_of(cols, 2 * w)}')
    for j, bc, bA, bB, ok in rows:
        print(f'   layer {j}: const-menu max {bc[0]} ({bc[1]}) | functional A {bA[0]} (h={bA[1]}) B {bB[0]} | verify {ok}')
    return rows
