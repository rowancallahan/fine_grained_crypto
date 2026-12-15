"""strat1_phi: forced-death closure Phi_c (Lemma-O propagation) and its overlap with R u X.
Rules for g in Phi_c (g constant on Q_c, g = gate(p,q)), p,q wires:
  AND-type (gate value g'=(p^i)&(q^j) with g' = 1 on Q_c): p and q constant on Q_c -> member inputs go into Phi_c.
  XOR-type: p|Q_c = q|Q_c + const: if one input is a top literal/constant, the other member is constant -> Phi_c;
            if one input is a LOW literal, the member input has trivial image -> Phi_c (dies);
            if both members, the LATER one (merge) -> Phi_c_dead (dies, not nec. constant).
Phi_c is seeded with X (all constant on Q_c)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strat1_an import *

def gate_info(A, wire):
    c = A.c; V = A.V; op, a, b = c['gates'][wire - V]; return op, a, b
def is_xor(op): return op in ((0, 1, 1, 0), (1, 0, 0, 1))
def phi(A, cc):
    V = A.V; cols = A.cols
    forced = set(); stack = []; dead = set()
    def add(mi):
        if mi is not None and mi not in forced: forced.add(mi); stack.append(mi)
    for x in A.X: add(x)
    while stack:
        mi = stack.pop(); wi = A.members[mi]
        op, a, b = gate_info(A, wi)
        ks = []
        for x in (a, b):
            if x < 0: ks.append(('zero', None))
            elif x in A.tops: ks.append(('top', None))
            elif x < V: ks.append(('low', None))
            else: ks.append(('mem', A.mwire.get(x)))
        # does this gate need the active-AND rule?
        if is_xor(op):
            m = [k for k in ks if k[0] == 'mem' and k[1] is not None]
            kinds = [k[0] for k in ks]
            if 'top' in kinds or 'zero' in kinds:
                for k in m: add(k[1])
            elif 'low' in kinds:
                for k in m: dead.add(k[1])
            else:
                if len(m) == 2: dead.add(max(m[0][1], m[1][1]))
        else:
            # value of the gate on Q_c (as computed by the wire, = g', complement-invariant: gate output itself)
            gv = int(cols[wi][A.sel[cc]][0])
            # AND-type with 4-bit table having single 1 (and-type) or single 0 (or-type)
            ones = sum(op)
            if ones == 1: active = (gv == 1)
            elif ones == 3: active = (gv == 0)
            else: active = False
            if active:
                for k in ks:
                    if k[0] == 'mem': add(k[1])
    return forced | dead

if __name__ == '__main__':
    for lab, c in all_families():
        try: A = An(c)
        except Exception as e: continue
        RX = A.RX(); out = []
        for cc in (0, 1):
            F = phi(A, cc)
            sound = F <= A.Dset[cc] | set()   # forced (constant or merged) members die
            out.append((len(F), len(F - RX), sound, len(A.extras(cc))))
        print(f"{lab:34s} n={A.n} RX={len(RX)} side0: |Phi|={out[0][0]} Phi\\RX={out[0][1]} sound={out[0][2]} E0={out[0][3]} | side1: |Phi|={out[1][0]} Phi\\RX={out[1][1]} sound={out[1][2]} E1={out[1][3]}")
