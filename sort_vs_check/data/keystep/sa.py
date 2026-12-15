"""Adversary B: local search over sorter circuits (rewire a gate input / change a gate op, keep only if all sorter outputs are
still computed by some wire up to complement; unused gates pruned).  Objective lexicographic (max kill over 2n extreme fixings, sum of kills).
Kill is monotone in the class set, so extra non-circuit classes never help: min over sorter circuits is exactly the min over SL families.
usage: sa.py start.json iters seed out.json"""
import sys, json, random, numpy as np
import census
start, iters, seed, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
random.seed(seed)
c0 = census.norm(json.load(open(start))); n, w = c0['n'], c0['w']; V = n * w; S = 1 << V
OPS = [o for o in range(16) if o not in (0, 15, 3, 12, 5, 10)]
def op4(o): return [(o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1]
# targets: sorted-key bit tables
a = np.arange(S)
want = []
keysT = []
for i in range(n):
    pass
tg = np.zeros((n * w, S), bool)
for x in range(S):
    ks = sorted(sum(((x >> (i*w + j)) & 1) << (w-1-j) for j in range(w)) for i in range(n))
    for i, k in enumerate(ks):
        for j in range(w):
            tg[i*w+j, x] = (k >> (w-1-j)) & 1
targets = [census.cn(t) for t in tg]
def evaluate(gates):
    """returns pruned circuit dict or None"""
    wires = [((a >> v) & 1).astype(bool) for v in range(V)]
    for op, x, y in gates:
        t = np.array(op, bool); wires.append(t[2*wires[x].astype(int) + wires[y].astype(int)])
    keys = {}
    for i, W in enumerate(wires):
        keys.setdefault(census.cn(W), i)
    outs = []
    for t in targets:
        if t not in keys: return None
        outs.append(keys[t])
    need = set(); stack = [o for o in outs if o >= V]
    while stack:
        o = stack.pop()
        if o in need: continue
        need.add(o); op, x, y = gates[o - V]
        for z in (x, y):
            if z >= V: stack.append(z)
    order = sorted(need); remap = {i: i for i in range(V)}
    ng = []
    for o in order:
        op, x, y = gates[o - V]; ng.append([op, remap[x], remap[y]]); remap[o] = V + len(ng) - 1
    return dict(n=n, w=w, gates=ng, outputs=[remap[o] for o in outs])
cur = evaluate(c0['gates']); assert cur is not None
def score(c):
    ks = census.kills_only(c); return (max(ks), sum(ks)), ks
cs, cks = score(cur); best = (cs, cur); print('start', cs, cks, len(cur['gates']), flush=True)
for it in range(iters):
    g = [list(x) for x in cur['gates']]
    t = random.randrange(len(g)); r = random.random()
    if r < 0.4: g[t][1] = random.randrange(V + t)
    elif r < 0.8: g[t][2] = random.randrange(V + t)
    else: g[t][0] = op4(random.choice(OPS))
    nc = evaluate(g)
    if nc is None: continue
    ns, nks = score(nc)
    if ns <= cs or random.random() < 0.02:
        cur, cs = nc, ns
        if cs < best[0]:
            best = (cs, cur); print(it, 'best', cs, nks, len(cur['gates']), flush=True)
json.dump(best[1], open(outp, 'w'))
print('FINAL', best[0], '4w-3 =', 4*w - 3)
