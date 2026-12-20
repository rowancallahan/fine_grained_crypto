#!/usr/bin/env python3
"""Simulated annealing at width m for a B2 family containing the 2m sorter outputs
with BOTH ties killing <= K. cost = 50*missing + max(kill0,kill1) + 0.1*min(...)  (kills use the exact evaluator).
usage: sa.py m r seed iters [start_json_or_none]"""
import sys, json, random, math, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ev import *
m, r, seed, iters = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
start = sys.argv[5] if len(sys.argv) > 5 else 'none'
rnd = random.Random(seed)
nin = 2*m
V, FULL = var_tables(nin)
TARGET = set(sorter_out_tables(m))
V2, FULL2 = var_tables(nin-2)
INP = {c: [FULL2 if c else 0] + V2[:m-1] + [FULL2 if c else 0] + V2[m-1:] for c in (0, 1)}
OPS = [(0,0,0,1),(0,1,1,1),(0,1,0,0),(0,0,1,0),(0,1,1,0),(1,0,0,0),(1,1,1,0),(1,0,0,1),(1,1,0,1),(1,0,1,1)]
def evalc(gates):
    w = run(nin, gates, V, FULL)
    have = set(w) & TARGET
    missing = len(TARGET) - len(have)
    N0 = len(classes(w[nin:], V, FULL))
    ks = []
    for c in (0, 1):
        wr = run(nin, gates, INP[c], FULL2)
        ks.append(N0 - len(classes(wr[nin:], V2, FULL2)))
    return missing, N0, ks
def cost(e):
    missing, N0, ks = e
    return 50*missing + max(ks) + 0.1*min(ks)
def load(fn):
    c = json.load(open(fn)); mm = c['w']; assert mm == m
    return [(a, b, tuple(tt)) for tt, a, b in c['gates']]
def rand_gate(idx):
    return (rnd.randrange(nin+idx), rnd.randrange(nin+idx), rnd.choice(OPS))
if start != 'none':
    gates = load(start)
else:
    gates = [rand_gate(i) for i in range(r)]
while len(gates) < r:
    gates.append(rand_gate(len(gates)))
cur = evalc(gates); cc = cost(cur); best = (cc, list(gates), cur)
T0, T1 = 1.5, 0.15
t0 = time.time()
for it in range(iters):
    T = T0 * (T1/T0) ** (it/iters)
    g2 = list(gates)
    i = rnd.randrange(r)
    x = rnd.random()
    if x < 0.5:
        j, k, tt = g2[i]
        if rnd.random() < 0.5: j = rnd.randrange(nin+i)
        else: k = rnd.randrange(nin+i)
        g2[i] = (j, k, tt)
    elif x < 0.7:
        j, k, tt = g2[i]; g2[i] = (j, k, rnd.choice(OPS))
    elif x < 0.9:
        g2[i] = rand_gate(i)
    else:  # swap adjacent-compatible: re-randomise two gates
        i2 = rnd.randrange(r); g2[i] = rand_gate(i); g2[i2] = rand_gate(i2)
    e = evalc(g2); c2 = cost(e)
    if c2 <= cc or rnd.random() < math.exp((cc-c2)/T):
        gates, cur, cc = g2, e, c2
        if cc < best[0]: best = (cc, list(gates), cur)
    if it % 20000 == 0:
        print(it, 'cur', cur, 'best', best[0], best[2], flush=True)
print('FINAL m=%d r=%d seed=%d best cost %.1f eval(missing,N,kills)=%s time %.0f' % (m, r, seed, best[0], best[2], time.time()-t0))
json.dump({'m': m, 'r': r, 'gates': [[a,b,list(t)] for a,b,t in best[1]], 'eval': best[2]}, open(f'/tmp/claude-0/s/485910380405/scratchpad/sa_{m}_{r}_{seed}.json', 'w'))
