"""NAND checker constructions.  chain_checker(n, w): LSB-first ripple per pair with the 5-gate
carry step  r' = maj(!a, b, r):
    g3 = NAND(a, r); g4 = NAND(a, g3); g5 = NAND(r, g3); g6 = NAND(b, g4); r' = NAND(g5, g6)
(LSB: nb = NAND(b,b); r = NAND(a, nb) = [a <= b]), pair cost 5w-3; the n-1 pair results
are combined by an AND tree (NAND + inverter).  Wires: inputs p = i*w + j (j=0 MSB)."""
from circ import Circ
NAND = [1, 1, 1, 0]


def pair_nand(c, A, B):
    """A, B: wire lists MSB first; returns wire of [A <= B] (5w-3 gates)"""
    w = len(A)
    nb = c.gate(B[w - 1], B[w - 1], NAND)
    r = c.gate(A[w - 1], nb, NAND)
    for j in range(w - 2, -1, -1):
        a, b = A[j], B[j]
        g3 = c.gate(a, r, NAND); g4 = c.gate(a, g3, NAND); g5 = c.gate(r, g3, NAND)
        g6 = c.gate(b, g4, NAND); r = c.gate(g5, g6, NAND)
    return r


def and_tree(c, xs):
    acc = xs[0]
    for x in xs[1:]:
        t = c.gate(acc, x, NAND)
        acc = c.gate(t, t, NAND)
    return acc


def chain_checker(n, w):
    c = Circ(n * w)
    key = lambda i: [i * w + j for j in range(w)]
    rs = [pair_nand(c, key(i), key(i + 1)) for i in range(n - 1)]
    c.outputs = [and_tree(c, rs)]
    return c


def gate_list(c):
    """explicit export for Lean: inputs 0..N-1, gate g is wire N+g = NAND(a, b)"""
    return {'N': c.N, 'gates': [[a, b] for a, b, _ in c.gates], 'out': c.outputs[0]}


# ---- 3-key tail (SAT-optimal, 11 gates for the two MSB steps + their AND, w >= 2):
# inputs a,b,c = MSB bits of keys k, k+1, k+2 ; r1, r2 = carries of the pairs (k,k+1), (k+1,k+2) after bits 1..w-1
TAIL = [(1, 2), (1, 3), (0, 6), (3, 6), (5, 8), (7, 8), (4, 9), (2, 10), (11, 12), (7, 13), (14, 14)]   # wires: a,b,c,r1,r2 = 0..4, gates 5..15


def tail3(c, a, b, cc, r1, r2):
    wires = [a, b, cc, r1, r2]
    for x, y in TAIL:
        wires.append(c.gate(wires[x], wires[y], NAND))
    return wires[-1]


def carry_to_msb(c, A, B):
    """carry of [A<=B] after processing bits w-1..1 (excluding the MSB step), w >= 2"""
    w = len(A)
    nb = c.gate(B[w - 1], B[w - 1], NAND)
    r = c.gate(A[w - 1], nb, NAND)
    for j in range(w - 2, 0, -1):
        a, b = A[j], B[j]
        g3 = c.gate(a, r, NAND); g4 = c.gate(a, g3, NAND); g5 = c.gate(r, g3, NAND)
        g6 = c.gate(b, g4, NAND); r = c.gate(g5, g6, NAND)
    return r


def msb_step(c, a, b, r):
    g3 = c.gate(a, r, NAND); g4 = c.gate(a, g3, NAND); g5 = c.gate(r, g3, NAND)
    g6 = c.gate(b, g4, NAND)
    return c.gate(g5, g6, NAND)


def tail_checker(n, w):
    """w >= 2: pairs grouped two at a time through the 3-key tail (saves 1 gate per group)"""
    c = Circ(n * w)
    key = lambda i: [i * w + j for j in range(w)]
    r = [carry_to_msb(c, key(i), key(i + 1)) for i in range(n - 1)]
    parts = []
    i = 0
    while i + 1 < n - 1:
        parts.append(tail3(c, i * w, (i + 1) * w, (i + 2) * w, r[i], r[i + 1]))
        i += 2
    if i == n - 2:
        parts.append(msb_step(c, i * w, (i + 1) * w, r[i]))
    c.outputs = [and_tree(c, parts)]
    return c
