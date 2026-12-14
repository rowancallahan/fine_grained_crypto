"""Adversary builders against the whole layer menu (family 3).  Masked-arithmetic builders of keyfix/gen.py (chain mask over all variables, 'chain')
and blockzero/sorter.py (top layer masked by two other variables, 'top'), with per-ITEM loss accounting: a new class whose image under item r is
trivial / already present counts as a loss for r; a gate is refused if some item's counter would exceed `cap` (outputs are exempt).
usage: python3 lmadv.py mode n wp cap seed0 seed1 [tl]     mode in chain|top ; cap<0 = no accounting"""
import sys, os, random, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix')); sys.path.insert(0, os.path.join(HERE, '..', 'blockzero'))
import sorter as S
from sorter import M, mand, mxor, reveal, neg, NETS
import kf, lm, gen
from kadv_all import sort_tables, to_circuit, unmask_gen

def sel_idx(V, rho):
    """original-input index in the MF convention (variable v is bit v of the index) for every residual assignment"""
    surv = [v for v in range(V) if v not in rho]; m = len(surv); R = 1 << m
    r = np.arange(R, dtype=np.int64)
    val = {v: (r >> k) & 1 for k, v in enumerate(surv)}
    for v, s in rho.items():
        if s[0] == 'c': val[v] = np.full(R, s[1], dtype=np.int64)
    for v, s in rho.items():
        if s[0] == 'v': val[v] = val[s[1]] ^ s[2]
    idx = np.zeros(R, dtype=np.int64)
    for v in range(V): idx |= val[v] << v
    return idx

class MFI(gen.MF):
    def __init__(self, n, w, items, cap):
        gen.MF.__init__(self, n, w, [], cap)
        for it in items:
            idx = sel_idx(self.V, it['rho'])
            self.sels.append((idx, None))
            self.rtriv.append({self.rnorm(0, idx)} | {self.rnorm(self.var[v], idx) for v in range(self.V)})
            self.rcls.append(set()); self.loss.append(0)

def build_chain(n, w, items, cap, seed, nlin=30):
    gen.NLIN = nlin
    rng = random.Random(seed); F = MFI(n, w, items, cap if cap >= 0 else 10 ** 9)
    kl = list(range(n)); rng.shuffle(kl); bits = {k: rng.sample(range(w), w) for k in range(n)}
    order = [kl[0] * w + bits[kl[0]].pop(), kl[0] * w + bits[kl[0]].pop()]
    while any(bits.values()):
        for k in kl:
            if bits[k]: order.append(k * w + bits[k].pop())
    P = [F.add('xor', F.var[order[0]], F.var[order[1]], allow_lost=True)]
    for v in order[2:]: P.append(F.add('xor', P[-1], F.var[v], allow_lost=True))
    Q = F.add('xor', P[-1], F.var[order[0]], allow_lost=True)
    gen.mand = gen.wrap(gen.mand0); gen.mxor = gen.wrap(gen.mxor0)
    S.pool_pick = lambda F_, rng_, k: rng_.sample(F_.pool, k)
    true = {order[0]: M(Q, [P[-1]], 0, F.var[order[0]]), order[1]: M(P[0], [Q, P[-1]], 0, F.var[order[1]])}
    for i in range(1, len(P)): true[order[i + 1]] = M(P[i], [P[i - 1]], 0, F.var[order[i + 1]])
    F.pool = list(P[1:]); F.grow = True
    base = list(P) + [Q]; F.strict = True
    for rep in range(nlin * 20):
        if len(F.pool) >= nlin + len(P): break
        a_, b_ = rng.sample(base + F.pool, 2); F.add('xor', a_, b_)
    F.strict = False
    return F, rng, [[true[i * w + j] for j in range(w)] for i in range(n)]

def build_top(n, w, items, cap, seed, nlin=30):
    rng = random.Random(seed); F = MFI(n, w, items, cap if cap >= 0 else 10 ** 9)
    gen.mand = gen.wrap(gen.mand0); gen.mxor = gen.wrap(gen.mxor0)
    S.pool_pick = lambda F_, rng_, k: rng_.sample(F_.pool, k)
    low = [i * w + j for i in range(n) for j in range(1, w)] or list(range(n * w))
    K = []; pool = []
    for i in range(n):
        v = i * w
        l, l2 = rng.sample([u for u in range(n * w) if u != v], 2)
        r = F.add('xor', F.var[v], F.var[l], allow_lost=True); r = F.add('xor', r, F.var[l2], allow_lost=True)
        K.append([M(r, [F.var[l], F.var[l2]], 0, F.var[v])] + [M(F.var[i * w + j], [], 0, F.var[i * w + j]) for j in range(1, w)])
        pool.append(r)
    F.pool = pool + [F.var[v] for v in range(n * w)]; F.grow = True
    return F, rng, K

STATE = {}   # filled while building: F (partial family), stage (offending comparator/bit/gate), for dump_partial

def dump_partial(path, extra=None):
    """write the partial family at the moment of failure: gates as (op, a_idx, b_idx) over wire ids (0..V-1 vars, V+t gates)
    in construction order, plus the offending gate description, per-item loss counters and the item names."""
    F = STATE['F']; V = F.V; wid = {F.var[v]: v for v in range(V)}; gates = []
    for t in F.order:
        op, a, b = F.defs[t]
        if op == 'xor': op4 = (0, 1, 1, 0)
        else:
            i, j = op; op4 = tuple(int(((x ^ i) & (y ^ j))) for x in (0, 1) for y in (0, 1))
        gates.append((op4, wid[a] if a in wid else (-1 if a == 0 else None), wid[b] if b in wid else (-1 if b == 0 else None)))
        wid[t] = V + len(gates) - 1
    for k, (op4, a, b) in enumerate(gates):   # resolve gate inputs (second pass, defs order guarantees availability)
        t = F.order[k]; op, aa, bb = F.defs[t]
        gates[k] = (op4, wid.get(aa, -1), wid.get(bb, -1))
    json.dump(dict(n=F.n, w=F.w, gates=gates, outputs=[], stage=STATE.get('stage'), loss=F.loss, N=F.N, extra=extra), open(path, 'w'))

def build(mode, n, w, items, cap, seed):
    F, rng, Kk = (build_chain if mode == 'chain' else build_top)(n, w, items, cap, seed)
    STATE['F'] = F; STATE['stage'] = 'init'
    gen.mand = gen.wrap(gen.mand0); gen.mxor = gen.wrap(gen.mxor0)
    F.strict = True
    mand_, mxor_ = gen.mand, gen.mxor
    for (a, b) in NETS[n]:
        A, Bk = Kk[a], Kk[b]; g = None; ts = [None] * w
        for j in range(w - 1, -1, -1):
            STATE['stage'] = f'cmp({a},{b}) bit{j} t=mxor'; ts[j] = mxor_(F, A[j], Bk[j], rng)
            STATE['stage'] = f'cmp({a},{b}) bit{j} h=mand(A&~B)'; h = mand_(F, A[j], neg(F, Bk[j]), rng)
            if g is None: g = h
            else:
                STATE['stage'] = f'cmp({a},{b}) bit{j} mand(~t&g)'; u_ = mand_(F, neg(F, ts[j]), g, rng)
                STATE['stage'] = f'cmp({a},{b}) bit{j} mxor(h,..)'; g = mxor_(F, h, u_, rng)
        mn = []; mx = []
        for j in range(w):
            STATE['stage'] = f'cmp({a},{b}) bit{j} p=mand(g&t)'; p = mand_(F, g, ts[j], rng)
            STATE['stage'] = f'cmp({a},{b}) bit{j} swap'; mx.append(mxor_(F, Bk[j], p, rng)); mn.append(mxor_(F, A[j], p, rng))
        Kk[a], Kk[b] = mn, mx
    F.strict = False; F.cap = 10 ** 9
    import kadv_all as KA; KA.S = S
    outs = []
    for i in range(n):
        for j in range(w):
            m = Kk[i][j]
            outs.append(unmask_gen(F, m, rng) if (m.lits and m.W not in F.var) else (m.W if not m.lits and m.W in F.var else reveal(F, m, rng, lost_ok=True)))
    return F, outs

if __name__ == '__main__':
    mode = sys.argv[1]; n, wp, cap, s0, s1 = map(int, sys.argv[2:7]); tl = float(sys.argv[7]) if len(sys.argv) > 7 else 1e9
    ctx = lm.Ctx(n, wp); items = ctx.items
    ok = fail = 0; best = None; t00 = time.time(); errs = {}
    for seed in range(s0, s1):
        if time.time() - t00 > tl: break
        try: F, outs = build(mode, n, wp, items, cap, seed)
        except (RuntimeError, AssertionError, ValueError, IndexError, KeyError) as e:
            os.makedirs(os.path.join(HERE, 'partial'), exist_ok=True)
            if 'F' in STATE: dump_partial(os.path.join(HERE, 'partial', f'{mode}_{n}_{wp}_cap{cap}_s{seed}.json'), repr(e))
            fail += 1; errs[repr(e)[:40]] = errs.get(repr(e)[:40], 0) + 1; continue
        try:
            c = to_circuit(F, outs); r = ctx.report(c)
        except AssertionError as e: fail += 1; errs['notsorter'] = errs.get('notsorter', 0) + 1; continue
        ok += 1
        if best is None or r['mmax'] < best[0]:
            best = (r['mmax'], r['zmax'], seed, r['N'], r['marg']); json.dump(c, open(f'adv_{mode}_{n}_{wp}_c{cap}.json', 'w'))
    print(f'{mode} (n,w\')=({n},{wp}) cap={cap} seeds {s0}-{s1}: built {ok} failed {fail} {errs} best(menu_max,Zmax,seed,N,arg)={best} t={time.time()-t00:.0f}s', flush=True)
