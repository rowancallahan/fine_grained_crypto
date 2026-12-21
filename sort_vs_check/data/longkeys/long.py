"""Long-key data for the 3-key sorter (21w-12 comparator-network family).
Usage: python3 long.py W [M]   -> prints JSON summary.
Samples: M structured inputs (keys share random-length MSB prefixes, roles permuted), bit-parallel."""
import sys, os, json, random, itertools
sys.path.insert(0, '../machine')
from programs import sorter_from_network
W = int(sys.argv[1]); M = int(sys.argv[2]) if len(sys.argv) > 2 else 8192
NK = int(os.environ.get('NK', '3'))
NET = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)]}[NK]
import os
from circ import simplify, Circ
P = os.environ.get('CIRC', f'../machine/circuits/sort_{NK}_{W}.json')
if os.path.exists(P):
    c = Circ.from_json(json.load(open(P))); SRC = P
else:
    c = simplify(sorter_from_network(NK, W, NET)); SRC = 'programs.sorter_from_network + simplify'
N = NK * W
assert c.size <= {2: 8, 3: 21}[NK] * W, c.size
MASK = (1 << M) - 1
rng = random.Random(W)

def sample():
    ks = [[rng.getrandbits(1) for _ in range(W)] for _ in range(NK)]
    for i in range(1, NK):
        p = rng.randint(0, W); ks[i][:p] = ks[i - 1][:p]
    rng.shuffle(ks)
    return ks
S = [sample() for _ in range(M)]
base = [0] * N
for m, ks in enumerate(S):
    for i in range(NK):
        for j in range(W):
            if ks[i][j]: base[i * W + j] |= 1 << m
# order type per sample: tuple of comparisons
def otype(ks):
    v = [int(''.join(map(str, k)), 2) for k in ks]
    return tuple((v[a] > v[b]) - (v[a] < v[b]) for a, b in itertools.combinations(range(NK), 2))
tmask = {}
for m, ks in enumerate(S):
    t = otype(ks); tmask[t] = tmask.get(t, 0) | (1 << m)

def sim(inp):
    v = list(inp)
    for a, b, tt in c.gates:
        x, y = v[a], v[b]; r = 0
        if tt[0]: r |= ~x & ~y
        if tt[1]: r |= ~x & y
        if tt[2]: r |= x & ~y
        if tt[3]: r |= x & y
        v.append(r & MASK)
    return v

def canon(x): return x if not (x & 1) else (~x & MASK)

def classes(v):
    lits = {canon(v[i]) for i in range(N)}
    s = set()
    for x in v[N:]:
        if x in (0, MASK): continue
        k = canon(x)
        if k not in lits: s.add(k)
    return len(s)

def tie(levels, val):
    inp = list(base)
    for j in levels:
        for i in range(NK): inp[i * W + j] = MASK if val else 0
    return inp

v0 = sim(base)
# correctness on samples
out = [v0[o] for o in c.outputs]
for m in range(0, M, 97):
    keys = [int(''.join(str((out[i * W + j] >> m) & 1) for j in range(W)), 2) for i in range(NK)]
    ins = sorted(int(''.join(map(str, k)), 2) for k in S[m])
    assert keys == ins, (m, keys, ins)

res = {'src': SRC, 'w': W, 'size': c.size, 'M': M, 'classes_full': classes(v0)}
for name, order in (('top', list(range(W))), ('bottom', list(range(W - 1, -1, -1)))):
    for val in (0, 1):
        cnt = [res['classes_full']]
        for k in range(1, W + 1):
            cnt.append(classes(sim(tie(order[:k], val))))
        res[f'{name}{val}'] = [cnt[k] - cnt[k + 1] for k in range(W)]
# (b) structural level span, and functions of the order type
span = []
for x in range(N): span.append(1 << (x % W))
for a, b, _ in c.gates: span.append(span[a] | span[b])
multi = sum(1 for g in range(c.size) if bin(span[N + g]).count('1') > 1)
def of_order(x):
    return x not in (0, MASK) and all((x & t) in (0, t) for t in tmask.values())
orderf = [g for g in range(c.size) if of_order(v0[N + g])]
res['gates_multi_level'] = multi
res['gates_single_level'] = c.size - multi
res['gates_fn_of_order'] = len(orderf)
res['order_types_seen'] = len(tmask)
print(json.dumps(res))
if '--dbg' in sys.argv:
    vals=[[int(''.join(map(str,k)),2) for k in ks] for ks in S]
    le01=sum(1<<m for m,v in enumerate(vals) if v[0]<=v[1])
    print('le01 present', any(canon(x)==canon(le01) for x in v0[N:]))
    for g in range(c.size):
        x=v0[N+g]; bad=sum(1 for t in tmask.values() if (x&t) not in (0,t))
        if bad<=2: print(g, bad, bin(span[N+g]).count('1'))
