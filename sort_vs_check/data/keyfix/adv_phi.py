"""Adversary: local search / annealing minimising max over the 2n extreme key fixings of the Phi-drop, keeping exact sorting.
State = SL circuit (list of (op4,a,b), wires 0..V-1 inputs).  Objective evaluated on the LIVE sub-circuit (cone of the sorter outputs;
unused wires are dropped since they can only increase drops).  Moves (all keep every live wire function, except 'repair'):
  resynth  : re-realise one gate's function from a different pair of earlier wires (any wire, dead ones included)
  addgate  : add a random gate at a random position (a pool wire for later resynth)
  repair   : replace a gate by a gate of a different function T', then re-realise every damaged live gate from the pool
Usage: python3 adv_phi.py file.json iters seed [out.json]"""
import sys, json, random, math, time
from phi import *

class Ev:
    def __init__(s, n, w):
        s.n, s.w, s.V = n, w, n * w
        s.vt = var_tables(s.V); s.FULL = (1 << (1 << s.V)) - 1
        s.F = sorter_tables(n, w)
        s.Fc = [min(f, f ^ s.FULL) for f in s.F]
        s.Fcs = set(s.Fc)
        s.masks = []
        for k in range(n):
            for val in (0, (1 << w) - 1):
                fixed = {k * w + j: (val >> (w - 1 - j)) & 1 for j in range(w)}
                M = cube_mask(s.V, fixed)
                free = [s.vt[v] for v in range(s.V) if v not in fixed]
                Fp = residual_sorter(n, w, k, val, s.V)
                s.masks.append((k, val, M, free, Fp))
    def tables(s, gates):
        wires = list(s.vt); FULL = s.FULL
        for op, a, b in gates:
            A = 0 if a == -1 else wires[a]; B = 0 if b == -1 else wires[b]; r = 0
            if op[0]: r |= (A ^ FULL) & (B ^ FULL)
            if op[1]: r |= (A ^ FULL) & B
            if op[2]: r |= A & (B ^ FULL)
            if op[3]: r |= A & B
            wires.append(r)
        return wires
    def live(s, gates, wires):
        """indices of live wires, or None if some output class missing"""
        V = s.V; pos = {}
        for i, t in enumerate(wires):
            c = min(t, t ^ s.FULL)
            if c in s.Fcs and c not in pos: pos[c] = i
        if len(pos) < len(s.Fcs): return None
        stack = list(pos.values()); seen = set()
        while stack:
            x = stack.pop()
            if x in seen: continue
            seen.add(x)
            if x >= V:
                _, a, b = gates[x - V]
                if a >= 0: stack.append(a)
                if b >= 0: stack.append(b)
        return seen
    def score(s, gates, wires=None, full=False):
        if wires is None: wires = s.tables(gates)
        L = s.live(gates, wires)
        if L is None: return None
        lw = [wires[i] for i in sorted(L)] + s.vt
        I0 = Inst(lw, s.FULL, s.vt, s.F)
        U = [s.FULL] + s.vt + I0.nonout
        d0 = rank(U)
        drops = []; rls = []
        for k, val, M, free, Fp in s.masks:
            I1 = Inst(lw, M, free, Fp)
            drops.append(I0.Phi - I1.Phi)
            if full: rls.append(d0 - rank([u & M for u in U]) - s.w)
        if full: return max(drops), sum(drops), I0.N, I0.Phi, drops, rls
        return max(drops), sum(drops), I0.N

def realise(ev, T, wires, upto, cand_first=(), tries=400, rng=random):
    """find (op,a,b) with a,b < upto realising table T exactly. returns list of candidates (up to a few)"""
    FULL = ev.FULL; res = []
    def try_pair(a, b):
        A = wires[a]; B = wires[b]
        regs = ((A ^ FULL) & (B ^ FULL), (A ^ FULL) & B, A & (B ^ FULL), A & B)
        op = []
        for R in regs:
            x = T & R
            if x == 0: op.append(rng.randint(0, 1) if R == 0 else 0)
            elif x == R: op.append(1)
            else: return None
        return (tuple(op), a, b)
    for a in cand_first:
        if a >= upto: continue
        for b in rng.sample(range(upto), min(upto, 60)):
            r = try_pair(a, b)
            if r: res.append(r)
    for _ in range(tries):
        a = rng.randrange(upto); b = rng.randrange(upto)
        r = try_pair(a, b)
        if r: res.append(r)
        if len(res) >= 6: break
    return res

def mutate(ev, gates, rng):
    V = ev.V; wires = ev.tables(gates); G = len(gates)
    mv = rng.random()
    gates = list(gates)
    if mv < 0.6:   # resynth
        t = rng.randrange(G)
        c = realise(ev, wires[V + t], wires, V + t, rng=rng)
        if not c: return None
        gates[t] = rng.choice(c); return gates
    if mv < 0.75:  # addgate at random position -> insert and shift
        p = rng.randrange(G + 1)
        a = rng.randrange(V + p); b = rng.randrange(V + p)
        op = tuple(rng.randint(0, 1) for _ in range(4))
        if op in ((0,0,0,0),(1,1,1,1)): return None
        new = []
        for i, (o, x, y) in enumerate(gates):
            sh = lambda z: z + 1 if z >= V + p else z
            new.append((o, sh(x) if x >= 0 else x, sh(y) if y >= 0 else y))
        new.insert(p, (op, a, b)); return new
    # repair move
    t = rng.randrange(G); a = rng.randrange(V + t); b = rng.randrange(V + t)
    op = tuple(rng.randint(0, 1) for _ in range(4))
    if op in ((0,0,0,0),(1,1,1,1)): return None
    if (op, a, b) == gates[t]: return None
    old = wires; gates[t] = (op, a, b)
    newW = list(old[:V + t]); 
    A = newW[a]; B = newW[b]; FULL = ev.FULL; r = 0
    if op[0]: r |= (A ^ FULL) & (B ^ FULL)
    if op[1]: r |= (A ^ FULL) & B
    if op[2]: r |= A & (B ^ FULL)
    if op[3]: r |= A & B
    newW.append(r); changed = {V + t} if r != old[V + t] else set()
    for u in range(t + 1, G):
        o, x, y = gates[u]
        if x in changed or y in changed:
            cand = realise(ev, old[V + u], newW, V + u, cand_first=[z for z in (x, y) if z >= 0 and z not in changed] or [0], tries=300, rng=rng)
            if not cand: return None
            gates[u] = rng.choice(cand)
        # recompute (should equal old)
        o, x, y = gates[u]
        A = 0 if x == -1 else newW[x]; B = 0 if y == -1 else newW[y]; r = 0
        if o[0]: r |= (A ^ FULL) & (B ^ FULL)
        if o[1]: r |= (A ^ FULL) & B
        if o[2]: r |= A & (B ^ FULL)
        if o[3]: r |= A & B
        newW.append(r)
        if r != old[V + u]: return None
    return gates

def compact(ev, gates):
    """drop dead gates"""
    V = ev.V; wires = ev.tables(gates); L = ev.live(gates, wires)
    keep = [i for i in range(V + len(gates)) if i in L or i < V]
    remap = {old: new for new, old in enumerate(keep)}
    new = []
    for i in keep:
        if i < V: continue
        o, a, b = gates[i - V]; new.append((o, remap[a] if a >= 0 else -1, remap[b] if b >= 0 else -1))
    return new

def anneal(ev, gates, iters, rng, T0=1.0, log=None):
    gates = compact(ev, gates)
    cur = ev.score(gates); best = (cur, gates)
    t0 = time.time()
    for it in range(iters):
        T = T0 * (1 - it / iters) + 0.02
        ng = mutate(ev, gates, rng)
        if ng is None: continue
        sc = ev.score(ng)
        if sc is None: continue
        d = (sc[0] - cur[0]) * 3 + (sc[1] - cur[1]) * 0.15 + (sc[2] - cur[2]) * 0.02
        if d <= 0 or rng.random() < math.exp(-d / T):
            gates, cur = ng, sc
            if it % 50 == 0 or True:
                if cur[0] < best[0][0] or (cur[0] == best[0][0] and cur[1] < best[0][1]):
                    best = (cur, list(gates))
        if it % 2000 == 1999:
            gates = compact(ev, gates); cur = ev.score(gates)
            if log: print(f"  it {it+1} cur={cur} best={best[0]} G={len(gates)} t={time.time()-t0:.0f}s", flush=True)
    return best

if __name__ == '__main__':
    fn, iters, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    c = load(fn); ev = Ev(c['n'], c['w']); rng = random.Random(seed)
    g0 = list(c['gates'])
    print(fn, 'start', ev.score(compact(ev, g0), full=True)[:4])
    best = anneal(ev, g0, iters, rng, log=True)
    full = ev.score(best[1], full=True)
    print('BEST maxdrop %d sumdrop %d N %d Phi %d drops %s rls %s ; w=%d 4w-2=%d 4.5w=%.1f' % (full[0], full[1], full[2], full[3], full[4], full[5], c['w'], 4*c['w']-2, 4.5*c['w']))
    if len(sys.argv) > 4:
        json.dump(dict(n=c['n'], w=c['w'], gates=[[list(o), a, b] for o, a, b in best[1]], outputs=[]), open(sys.argv[4], 'w'))
