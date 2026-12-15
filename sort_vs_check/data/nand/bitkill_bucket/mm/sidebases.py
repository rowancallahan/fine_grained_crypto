"""Side cost models for verified B2 constructions.
NAND: lazy-polarity technology mapping. Each B2 wire is represented by a NAND-circuit node plus an
inversion flag. AND-class gates (value = ±(l1 ∧ l2) for literals l1, l2) cost 1 NAND on the needed
literal polarities; XOR-class gates cost 4 NAND (XOR(a,b) = NAND(NAND(a,m),NAND(b,m)), m = NAND(a,b),
polarities absorbed into the output flag); a literal of the wrong polarity costs one inverter
NAND(x,x), cached; outputs of the wrong polarity cost one inverter. The mapped circuit is re-verified.
AND-count: number of non-linear gates (AND-class); XOR/XNOR/NOT/wires free."""
from circ import Circ, verify

NAND = [1, 1, 1, 0]

def classify(tt):
    """('and', pa, pb, out_neg) with value = out_neg XOR ((a XOR pa) AND (b XOR pb)) | ('xor', neg) |
    ('a', neg) | ('b', neg) | ('const', v)"""
    if tt[0] == tt[1] == tt[2] == tt[3]: return ('const', tt[0])
    if tt[0] == tt[1] and tt[2] == tt[3]: return ('a', tt[0])
    if tt[0] == tt[2] and tt[1] == tt[3]: return ('b', tt[0])
    if tt[0] == tt[3] and tt[1] == tt[2]: return ('xor', tt[0])
    # AND-class: exactly one or three ones
    ones = sum(tt)
    if ones == 1:
        idx = tt.index(1); pa, pb = 1 - (idx >> 1), 1 - (idx & 1)
        return ('and', pa, pb, 0)
    idx = tt.index(0); pa, pb = 1 - (idx >> 1), 1 - (idx & 1)
    return ('and', pa, pb, 1)

def and_count(c):
    return sum(1 for a, b, tt in c.gates if classify(tt)[0] == 'and')

def to_nand(c):
    N = c.N
    out = Circ(N)
    rep = [(p, 0) for p in range(N)]       # wire -> (node, inverted)
    inv = {}
    def lit(w, pol):                       # node carrying value (wire w) XOR pol
        node, neg = rep[w]
        if neg == pol: return node
        if node not in inv: inv[node] = out.gate(node, node, NAND)
        return inv[node]
    const_node = {}
    for a, b, tt in c.gates:
        k = classify(tt)
        if k[0] == 'and':
            _, pa, pb, oneg = k
            g = out.gate(lit(a, pa), lit(b, pb), NAND)     # = NOT(la AND lb)
            rep.append((g, 1 ^ oneg))
        elif k[0] == 'xor':
            na, ea = rep[a]; nb, eb = rep[b]
            m = out.gate(na, nb, NAND)
            x = out.gate(out.gate(na, m, NAND), out.gate(nb, m, NAND), NAND)   # XOR(na, nb)
            rep.append((x, ea ^ eb ^ k[1]))
        elif k[0] == 'a':
            node, neg = rep[a]; rep.append((node, neg ^ k[1]))
        elif k[0] == 'b':
            node, neg = rep[b]; rep.append((node, neg ^ k[1]))
        else:
            if 'c' not in const_node:
                n0 = rep[0][0]; const_node['c'] = out.gate(n0, lit(0, 1), NAND)   # = 1
            rep.append((const_node['c'], 1 ^ k[1]))
    outs = []
    for o in c.outputs:
        node, neg = rep[o]
        outs.append(node if not neg else lit(o, 0))
    out.outputs = outs
    return out
