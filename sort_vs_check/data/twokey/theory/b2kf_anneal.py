"""adversary: anneal exact B2 sorters to MINIMISE max over (key,c) of kill. usage: b2kf_anneal.py n w src.json slack seed secs out.json"""
import sys, json, random, time, math; sys.path.insert(0, '.')
from b2kf_lib import *
n, w, src, slack, seed, secs, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
rnd = random.Random(seed)
C = load(src); N = n * w; cap = size(C) + slack
vt, full, exp = expected(n, w)
# pad with dead gates (copies of random earlier wires) so structure can grow
for _ in range(slack + 4):
    C['gates'].append([rnd.randrange(N + len(C['gates'])), rnd.randrange(N + len(C['gates'])), [0, 1, 1, 0]])
def obj(C):
    s = size(C)
    if s > cap: return None
    pr = profile(C); return (max(pr.values()), sum(pr.values()), s)
def tts_apply(x, y, tt):
    nx, ny = full ^ x, full ^ y; r = 0
    if tt[0]: r |= nx & ny
    if tt[1]: r |= nx & y
    if tt[2]: r |= x & ny
    if tt[3]: r |= x & y
    return r
cur = obj(C); assert is_sorter(C) and cur, (is_sorter(C), cur)
best = cur; bestC = json.loads(json.dumps(C)); t0 = time.time(); T = 2.0; it = 0; acc = 0
G = len(C['gates'])
while time.time() - t0 < secs:
    it += 1; T = 2.0 * (1 - (time.time() - t0) / secs) + 0.05
    gi = rnd.randrange(G); W = N + gi
    a, b = rnd.randrange(W), rnd.randrange(W)
    if rnd.random() < 0.5: a, b = C['gates'][gi][0], b           # keep one fanin often
    tt = [rnd.randrange(2) for _ in range(4)]
    old = C['gates'][gi]; C['gates'][gi] = [a, b, tt]
    v = None
    if is_sorter(C):
        o = obj(C)
        if o is not None:
            d = (o[0] * 1000 + o[1]) - (cur[0] * 1000 + cur[1])
            if d <= 0 or rnd.random() < math.exp(-d / (T * 20)):
                cur = o; acc += 1
                if (o[0], o[1]) < (best[0], best[1]):
                    best = o; bestC = json.loads(json.dumps(C))
                continue
    C['gates'][gi] = old
# prune dead gates, renumber
L = live(bestC); mp = {i: i for i in range(N)}; gs = []
for gi in L:
    a, b, tt = bestC['gates'][gi]; mp[N + gi] = N + len(gs); gs.append([mp[a], mp[b], tt])
res = dict(n=n, w=w, gates=gs, outputs=[mp[o] for o in bestC['outputs']])
assert is_sorter(res)
res['profile'] = {f'{k},{c}': v for (k, c), v in profile(res).items()}; res['size'] = len(gs); res['maxkill'] = max(profile(res).values())
json.dump(res, open(out, 'w'))
print(n, w, 'seed', seed, 'slack', slack, 'start', obj(load(src)) if False else '', 'best (max,sum,size)', best, 'iters', it, 'acc', acc, flush=True)
