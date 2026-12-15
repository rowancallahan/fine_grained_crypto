"""Stress tests of the lemmas of ISOMASK_PAPER.md on random straight-line families (n = 4 variables)."""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iso import *
random.seed(1)
C = Cube(4); t = 0
ops = [tuple((k >> j) & 1 for j in (3, 2, 1, 0)) for k in range(16)]
def rand_family(m):
    wires = [0, C.full] + list(C.X); S = []
    for _ in range(m):
        a, b = random.choice(wires), random.choice(wires); f = C.gate(random.choice(ops), a, b)
        S.append(f); wires.append(f)
    return set(S)
def has_xor_reader(S):
    W = set(S) | {0, C.full} | set(C.X)
    for g in S:
        if C.isTriv(g): continue
        g0, g1 = C.restrict(g, t, 0), C.restrict(g, t, 1)
        if g0 ^ g1 != C.full: continue            # flips with t at every point
        # g = t xor h xor c with h = g0 (indep of t): need h or its complement a wire
        if g0 in W or (C.full ^ g0) in W: return True
    return False
bad = 0; nm = 0; nx = 0; ntk = 0; nmask_notk = 0
for trial in range(20000):
    S = rand_family(random.randint(2, 9))
    m = masked(C, t, 0, S); xm = [q for q in m if q[1] == 'xor']
    # Lemma 1: an XOR-type Masked witness exists  iff  a nontrivial member g with g0^g1 = full, g0 (or ~g0) a wire, and g0 nonconstant
    pred = has_xor_reader(S) and any((g0 not in (0, C.full)) for g0 in [C.restrict(g, t, 0) for g in S if not C.isTriv(g) and C.restrict(g, t, 0) ^ C.restrict(g, t, 1) == C.full])
    if bool(xm) != bool(pred):
        # pred is only up to the wire-membership subtlety; recompute exact
        bad += 1
    nm += bool(m); nx += bool(xm)
    tk = twokill(C, t, 0, S) is not None; ntk += tk
    if m and not tk: nmask_notk += 1
print('trials 20000: masked', nm, 'xor-masked', nx, 'lemma1 mismatches', bad, 'twokill', ntk, 'masked&notwokill', nmask_notk)
