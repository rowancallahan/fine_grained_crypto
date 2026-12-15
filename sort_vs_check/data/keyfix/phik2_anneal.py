"""Anneal on SL circuits minimising score = max_{k,c} rl_no (then sum rl_no, then N), exact sorting kept (mutations keep outputs
or are rejected when an output class disappears).  usage: phik2_anneal.py seedfile secs rngseed out.json [wsum] [Tstart]"""
import sys, time, random, math, json
from phik2 import *
import adv_phi

def compact(ev, gates):
    V = ev.V; wires = ev.tables(gates); L = ev.live(gates, wires)
    keep = [i for i in range(V + len(gates)) if i in L or i < V]
    remap = {o: nw for nw, o in enumerate(keep)}
    new = []
    for i in keep:
        if i < V: continue
        o, a, b = gates[i - V]; new.append((o, remap[a] if a >= 0 else -1, remap[b] if b >= 0 else -1))
    return new

def run(fn, secs, seed, out, wsum=0.3, T0=1.0, ev=None):
    c = load(fn); n, w = c['n'], c['w']
    ev = ev or Ev2(n, w); rng = random.Random(seed)
    gates = compact(ev, list(c['gates']))
    cur = ev.score(gates); best = (cur, gates); t0 = time.time(); it = 0
    obj = lambda sc: sc[0] * 3 + sc[1] * wsum + sc[2] * 0.02
    while time.time() - t0 < secs:
        it += 1
        T = T0 * (1 - (time.time() - t0) / secs) + 0.05
        ng = adv_phi.mutate(ev, gates, rng)
        if ng is None: continue
        sc = ev.score(ng)
        if sc is None: continue
        d = obj(sc) - obj(cur)
        if d <= 0 or rng.random() < math.exp(-d / T):
            gates, cur = ng, sc
            if obj(cur) < obj(best[0]): best = (cur, compact(ev, gates))
        if it % 300 == 0:
            gates = compact(ev, gates); cur = ev.score(gates)
    sc = ev.score(best[1])
    print(f"{fn} seed={seed} start={ev.score(compact(ev, list(c['gates'])))} best={sc} iters={it}", flush=True)
    json.dump(dict(n=n, w=w, gates=[[list(o), a, b] for o, a, b in best[1]], outputs=[]), open(out, 'w'))
    return sc

if __name__ == '__main__':
    fn, secs, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    run(fn, secs, seed, out, float(sys.argv[5]) if len(sys.argv) > 5 else 0.3, float(sys.argv[6]) if len(sys.argv) > 6 else 1.0)
