"""Anneal NAND sorter circuits (exactness verified on every accepted move, exhaustive) minimising
max over (key,side) of M(S)-M(S|rho).  usage: anneal_drop.py n w seed secs seed_kind [spares] [mask]
seed_kind: net-opt1|net-opt2|net-insert|net-bubble|b2map|best (load keystep_adv/best_n_w.json)."""
import sys, json, time, random; sys.path.insert(0, '.')
from keystep_lib import *

def shift(gates, outs, N, K):
    """prepend K spare gates; renumber."""
    def f(x): return x if x < N else x + K
    g = [[f(a), f(b)] for a, b in gates]
    return g, [f(o) for o in outs]

def run(n, w, seed, secs, kind, K=12, mask=False):
    rnd = random.Random(seed); N = n * w; tg = targets(n, w); msk = masks(n, w)
    if kind == 'b2map': gates, outs = b2_to_nand(json.load(open(f'../machine/circuits/sort_{n}_{w}.json')))
    elif kind == 'best': d = json.load(open(f'keystep_adv/best_{n}_{w}.json')); gates, outs = d['gates'], d['outputs']; K = 0
    else: gates, outs = sorter_net(n, w, NETS[n][kind[4:]])
    if kind != 'best':
        # prune dead
        LV = sorted(live(N, gates, outs)); mp = {i: i for i in range(N)}
        for j, g in enumerate(LV): mp[g] = N + j
        gates = [[mp[a], mp[b]] for a, b in (gates[g - N] for g in LV)]; outs = [mp[o] for o in outs]
        sp = []
        if mask:   # spare gates = XOR networks of random wire pairs among inputs/early
            while len(sp) + 4 <= K:
                a, b = rnd.sample(range(N), 2); b0 = N + len(sp)
                sp += [[a, b], [a, b0], [b, b0], [b0 + 1, b0 + 2]]
        while len(sp) < K:
            hi = N + len(sp); a, b = rnd.randrange(hi), rnd.randrange(hi); sp.append([min(a, b), max(a, b)])
        g2, outs = shift(gates, outs, N, K); gates = sp + g2
    val = tts(N, gates); assert sorts(val, outs, tg), 'seed not sorter'
    def score(val, gates, outs):
        LV = live(N, gates, outs); M0, dr = drops(N, gates, outs, msk, val, LV)
        return (max(dr.values()), M0 + sum(dr.values()) / 100.0), M0, dr
    cur, M0, dr = score(val, gates, outs); best = (cur, [g[:] for g in gates], outs[:], M0, dr)
    t0 = time.time(); it = 0; acc = 0
    while time.time() - t0 < secs:
        it += 1; G = len(gates)
        if rnd.random() < 0.1:   # retarget an output to an equal-function wire
            h = rnd.randrange(len(outs)); o = outs[h]; cand = [i for i in range(N + G) if val[i] == val[o] and i != o]
            if not cand: continue
            ng, no = gates, outs[:]; no[h] = rnd.choice(cand); nv = val
        else:
            gi = rnd.randrange(G); a, b = gates[gi]; hi = N + gi
            if rnd.random() < 0.5: a = rnd.randrange(hi)
            else: b = rnd.randrange(hi)
            if [min(a, b), max(a, b)] == gates[gi]: continue
            ng = [g[:] for g in gates]; ng[gi] = [min(a, b), max(a, b)]; no = outs
            nv = val[:N + gi] + [None] * (G - gi)
            full = base(N)[0]
            for k in range(gi, G): x, y = ng[k]; nv[N + k] = full ^ (nv[x] & nv[y])
            if not sorts(nv, no, tg): continue
        sc, M0n, drn = score(nv, ng, no)
        if sc <= cur or rnd.random() < 0.01:
            cur = sc; gates, outs, val = ng, no, nv; acc += 1
            if sc < best[0]: best = (sc, [g[:] for g in gates], outs[:], M0n, drn)
    sc, gates, outs, M0, dr = best
    # final: prune to live, verify
    LV = sorted(live(N, gates, outs)); mp = {i: i for i in range(N)}
    for j, g in enumerate(LV): mp[g] = N + j
    gates = [[mp[a], mp[b]] for a, b in (gates[g - N] for g in LV)]; outs = [mp[o] for o in outs]
    ok, M0, dr = report(n, w, gates, outs, tg)
    return dict(n=n, w=w, seed=seed, kind=kind, mask=mask, iters=it, accepted=acc, ok=ok, gates=len(gates), M=M0,
                maxdrop=max(dr.values()), drops={f'{k},{c}': v for (k, c), v in dr.items()}, g6w=6*w, g5w1=5*w-1,
                gate_list=gates, outputs=outs)

if __name__ == '__main__':
    n, w, seed, secs, kind = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
    K = int(sys.argv[6]) if len(sys.argv) > 6 else 12; mask = len(sys.argv) > 7 and sys.argv[7] == 'mask'
    r = run(n, w, seed, secs, kind, K, mask)
    fn = f'keystep_adv/anneal_{n}_{w}_{kind}_{seed}{"_mask" if mask else ""}.json'
    json.dump(r, open(fn, 'w')); print({k: v for k, v in r.items() if k not in ('gate_list', 'outputs', 'drops')}, flush=True)
