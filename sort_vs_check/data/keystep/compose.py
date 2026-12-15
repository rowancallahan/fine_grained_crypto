"""Adversary A: compose sorter(n,2) from comparator networks whose comparators are sort(2,2) circuits (all distinct class-sets found),
minimising max kill over the 2n extreme fixings.  usage: compose.py n iters seed"""
import sys, json, random, itertools, glob
import census
n = int(sys.argv[1]); iters = int(sys.argv[2]); random.seed(int(sys.argv[3])); w = 2
def load_circs():
    cs = []
    for p in ['../experiments/circs_2_2_9.json']:
        cs += json.load(open(p))
    for p in glob.glob('enum/set_2_2_*.jsonl') + glob.glob('enum/s_2_2_*.jsonl'):
        cs += [json.loads(l) for l in open(p)]
    seen = {}; 
    for c in cs:
        c = census.norm(dict(c)); _, _, V, S, wires = census.load(c)
        key = frozenset(census.cn(x) for x in wires[V:])
        if key not in seen: seen[key] = c
    return list(seen.values())
circs = load_circs(); print('distinct (2,2) comparator circuits:', len(circs), flush=True)
def sorts(seq, n):
    for a in range(1 << n):
        v = [(a >> i) & 1 for i in range(n)]
        for p, q in seq:
            if v[p] > v[q]: v[p], v[q] = v[q], v[p]
        if v != sorted(v): return False
    return True
pairs = [(p, q) for p in range(n) for q in range(p + 1, n)]
L = {3: 3, 4: 5}[n]
nets = [s for s in itertools.product(pairs, repeat=L) if sorts(s, n)]
print('networks', len(nets), flush=True)
def build(net, choice):
    V = n * w; gates = []; cur = list(range(V))     # cur[pos] wire of key bit
    for (p, q), ci in zip(net, choice):
        c = circs[ci]; ins = cur[p*w:(p+1)*w] + cur[q*w:(q+1)*w]
        wm = list(ins)
        for g in c['gates']:
            op, a, b = g
            gates.append([op, wm[a], wm[b]]); wm.append(V + len(gates) - 1)
        outs = [wm[o] for o in c['outputs']]
        cur[p*w:(p+1)*w] = outs[:w]; cur[q*w:(q+1)*w] = outs[w:]
    return dict(n=n, w=w, gates=gates, outputs=cur)
best = (10**9, 10**9)
bestc = None
def score(net, ch):
    ks = census.kills_only(build(net, ch)); return (max(ks), sum(ks)), ks
cur = None
for it in range(iters):
    if cur is None or random.random() < 0.15:
        net = random.choice(nets); ch = [random.randrange(len(circs)) for _ in net]
    else:
        net, ch = cur[0], list(cur[1])
        if random.random() < 0.2: net = random.choice(nets)
        ch[random.randrange(len(ch))] = random.randrange(len(circs))
    sc, ks = score(net, ch)
    if cur is None or sc <= cur[2] or random.random() < 0.05: cur = (net, ch, sc)
    if sc < best:
        best = sc; bestc = (net, ch); print(it, 'best', sc, ks, net, ch, flush=True)
net, ch = bestc
c = build(net, ch); json.dump(c, open(f'adv_compose_{n}_2.json', 'w'))
print('FINAL best (maxkill,sumkill)', best, '4w-3 =', 4*w-3)
