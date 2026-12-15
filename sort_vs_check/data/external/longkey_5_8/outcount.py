#!/usr/bin/env python3
"""Item 1/4 (data): number of distinct non-trivial output classes of the clamp family, maximised over spreads a.
exhaustive for small, hill-climb for (5,8),(8,8),(16,8); also trie bound  nw - sum(common prefix lengths)."""
import sys, itertools, random
sys.path.insert(0, '.')
from lk import *

def nclasses(a, n, w):
    tts = clamp_tts(a, n, w)
    N, Mx = classes(tts, w)
    return len(N), len(Mx), len(set(tts)) 

def fastclasses(a, n, w):
    tts = clamp_tts(a, n, w); full = (1 << (1 << w)) - 1
    lits = set()
    for v in range(w):
        t = tt_of(lambda r: (r >> v) & 1, w); lits |= {t, full ^ t}
    triv = lits | {0, full}
    return len(set(min(t, full ^ t) for t in tts if t not in triv))

def prefsum(a, w):
    aa = [0] + list(a) + [(1 << w) - 1]
    s = 0
    for j in range(len(aa) - 1):
        x = aa[j] ^ aa[j + 1]; s += w - x.bit_length()
    return s

if __name__ == '__main__':
    print("exhaustive over a (distinct, a_i in 0..2^w-1): n w | max N-classes | trie bound nw-sum(prefix) at argmax | nw | argmax a | #a-sets reaching max")
    for n, w in [(3,2),(3,3),(4,2),(4,3),(5,3),(3,4),(4,4),(5,4),(6,4),(3,5),(4,5)]:
        best = -1; arg = []
        for a in itertools.combinations(range(1, (1 << w)), n - 1):
            c = fastclasses(a, n, w)
            if c > best: best, arg = c, [a]
            elif c == best: arg.append(a)
        a0 = arg[0]
        print(f"{n} {w} | {best} | {n*w-prefsum(a0,w)} | {n*w} | {a0} | {len(arg)}", flush=True)
    random.seed(1)
    print("hill-climb large")
    for n, w in [(5,8),(8,8),(16,8)]:
        best = -1; arg = None
        for rep in range(6):
            a = sorted(random.sample(range(1, 1 << w), n - 1)); c = fastclasses(a, n, w)
            for it in range(1500):
                b = list(a); i = random.randrange(n - 1)
                b[i] = max(1, min((1 << w) - 1, b[i] + random.choice([-1, 1]) * random.choice([1, 2, 4, 8, 16, 32, 64])))
                if len(set(b)) < n - 1: continue
                b.sort(); cb = fastclasses(b, n, w)
                if cb >= c: a, c = b, cb
            if c > best: best, arg = c, a
        print(f"{n} {w} | {best} | trie {n*w-prefsum(arg,w)} | nw {n*w} | a={arg}", flush=True)
        # even-spread baseline
        a = [round(i * ((1 << w) - 1) / n) for i in range(1, n)]
        print(f"   even spread a={a}: classes {fastclasses(a,n,w)}")
