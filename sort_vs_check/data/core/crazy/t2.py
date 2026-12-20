import sys, random, itertools
from an import *
rnd = random.Random(5)
n2, o2, res2, st2 = load('S22_9')
n, outs = spec_sort(3, 2)
def compose(trip, net=((0, 1), (1, 2), (0, 1))):
    pos = [(k, 3 + k) for k in range(3)]
    gates = []
    for (i, j), (g2, f2, oi) in zip(net, trip):
        base = n + len(gates)
        mp = {0: pos[i][0], 1: pos[j][0], 2: pos[i][1], 3: pos[j][1]}
        m = lambda x: mp[x] if x < 4 else base + x - 4
        for a, b, op in g2:
            A, B = m(a), m(b)
            if A > B: A, B, op = B, A, (op[1], op[0], op[2])
            gates.append((A, B, op))
        pos[i] = (m(oi[0]), m(oi[2])); pos[j] = (m(oi[1]), m(oi[3]))
    return gates, pos
stat = Counter(); ex = {}
T = 400
for it in range(T):
    trip = [rnd.choice(res2) for _ in range(3)]
    gates, pos = compose(trip)
    tts = evalc(n, gates)
    got = [tts[pos[k][0]] for k in range(3)] + [tts[pos[k][1]] for k in range(3)]
    assert got == outs, 'compose wrong'
    fam = frozenset(tts[n:]); r = len(fam)
    for c in (0, 1):
        N = {}
        for S in itertools.chain.from_iterable(itertools.combinations(range(3), k) for k in range(4)):
            N[S] = len(residual_family(fam, n, {k: c for k in S})[0])
        total = r - N[(0, 1, 2)]
        L = tuple(N[tuple(sorted(set(range(3)) - {k}))] - N[(0, 1, 2)] for k in range(3))
        first = tuple(r - N[(k,)] for k in range(3))
        stat[(c, r, total, L)] += 1
print('composed 27-gate three-key w=2 sorters from %d two-key families, %d samples' % (len(res2), T))
print('(const, #classes, total top kill, last-step kill for last key = a,b,c): count')
for k, v in sorted(stat.items()): print('  ', k, v)
