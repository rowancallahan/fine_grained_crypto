# Random sorting networks on n one-bit lines with varied comparator implementations; report min over samples of max-kill.
import random, sys, itertools
from killeval import kills
n, trials = int(sys.argv[1]), int(sys.argv[2]); random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
AND, OR, XOR, ANDN = [0,0,0,1], [0,1,1,1], [0,1,1,0], [0,1,0,0]
def sorts(net):
    for x in itertools.product((0,1), repeat=n):
        v = list(x)
        for i, j in net:
            if v[i] > v[j]: v[i], v[j] = v[j], v[i]
        if v != sorted(v): return False
    return True
best = None; hist = {}
for _ in range(trials):
    net = []
    while not sorts(net): i, j = sorted(random.sample(range(n), 2)); net.append((i, j))
    # prune redundant comparators
    k = 0
    while k < len(net):
        t = net[:k] + net[k+1:]
        if sorts(t): net = t
        else: k += 1
    gates = []; v = list(range(n))
    def g(a, b, tt): gates.append([a, b, tt]); return n + len(gates) - 1
    for i, j in net:
        a, b = v[i], v[j]; mode = random.randrange(4)
        if mode == 0: lo = g(a, b, AND); hi = g(a, b, OR)
        elif mode == 1: lo = g(a, b, AND); x = g(a, b, XOR); hi = g(x, lo, XOR)
        elif mode == 2: hi = g(a, b, OR); x = g(a, b, XOR); lo = g(x, hi, XOR)
        else: lo = g(a, b, AND); d = g(b, lo, XOR); hi = g(a, d, OR)  # d = b & !a ; hi = a | d
        v[i], v[j] = lo, hi
    N, ks = kills(n, gates); m = max(ks.values()); hist[m] = hist.get(m, 0) + 1
    if best is None or m < best[0]: best = (m, N, net, sorted(ks.values()))
print('n', n, 'trials', trials, 'maxkill histogram', dict(sorted(hist.items())), 'best', best)
