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
