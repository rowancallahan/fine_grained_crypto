#!/usr/bin/env python3
"""Item 3: stacking  bound(n,k) = 3wk + L(n-k),  L = provable distinct-output-class bound of the spread residual (item 1 / item 2),
compared to existing 3nw-w-1 (= 3w(n-2) + (5w-1) two-key base) and the checker upper bound 5nw-n-5w-1.  w=8."""
import sys, random, json
sys.path.insert(0, '.')
import outcount, outcount2, build
w = 8
random.seed(7)
def climb1(m):
    if m == 1: return 0
    best = -1
    for rep in range(4):
        a = sorted(random.sample(range(1, 1 << w), m - 1)); c = outcount.fastclasses(a, m, w)
        for it in range(800):
            b = list(a); i = random.randrange(m - 1)
            b[i] = max(1, min((1 << w) - 1, b[i] + random.choice([-1, 1]) * random.choice([1, 2, 4, 8, 16, 32, 64])))
            if len(set(b)) < m - 1: continue
            b.sort(); cb = outcount.fastclasses(b, m, w)
            if cb >= c: a, c = b, cb
        best = max(best, c)
    return best
L1 = {m: climb1(m) for m in range(2, 17)}
print("L_clamp output-class bound (1 free key), w=8:", L1, flush=True)
L2 = {2: None}
for m in (3, 4, 5, 6, 8):
    best = -1
    for rep in range(2):
        a = sorted(random.sample(range(1, 1 << w), m - 2)); c = outcount2.nclass(a, m, w)
        for it in range(60):
            b = list(a); i = random.randrange(m - 2)
            b[i] = max(1, min((1 << w) - 1, b[i] + random.choice([-1, 1]) * random.choice([1, 4, 16, 64])))
            if len(set(b)) < m - 2: continue
            b.sort(); cb = outcount2.nclass(b, m, w)
            if cb >= c: a, c = b, cb
        best = max(best, c)
    L2[m] = best
print("L_two output-class bound (2 free keys), w=8:", L2, flush=True)
print("\nstacking table  (n | existing 3nw-w-1 | checker ub | best k and 3wk+L1(n-k) | best with L2 | k=n-2 base (5w-1) )")
rows = {}
for n in (5, 8, 16):
    ex = 3 * n * w - w - 1; chk = 5 * n * w - n - 5 * w - 1
    b1 = max((3 * w * k + L1[n - k], k) for k in range(0, n - 1))
    b2 = max((3 * w * k + L2[n - k], k) for k in range(0, n - 2) if (n - k) in L2)
    rows[n] = dict(existing=ex, checker=chk, stack1=b1, stack2=b2)
    print(n, ex, chk, b1, b2, flush=True)
print("\nconstruction upper bounds NF(S|rho) (explicit, hash-consed) at the spreads used:")
for n in (5, 8, 16):
    a = [round(i * ((1 << w) - 1) / n) for i in range(1, n)]
    print(n, "clamp1 construction", build.clamp1(a, n, w), "ratio to nw", round(build.clamp1(a, n, w) / (n * w), 2))
json.dump({'L1': L1, 'L2': L2, 'rows': rows}, open('stack_out.json', 'w'))
