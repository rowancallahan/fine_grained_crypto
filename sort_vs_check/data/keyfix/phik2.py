"""PhiLemmaK2 adversary library.  score(S) = max over keys k, sides c in {0^w,1^w} of rl_no(S,k,c),
rl_no = dim U_no - dim (U_no restricted to the subcube) - w,  U_no = span(1, inputs, non-output classes of S).
Circuits are lists of (op4,a,b) over wires 0..V-1 (inputs); only the class set matters."""
import os, sys, json, random, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phi import *

class Ev2:
    def __init__(s, n, w):
        s.n, s.w, s.V = n, w, n * w
        s.vt = var_tables(s.V); s.FULL = (1 << (1 << s.V)) - 1
        s.F = sorter_tables(n, w)
        s.Fcs = {min(f, f ^ s.FULL) for f in s.F}
        s.triv = {0} | {min(v, v ^ s.FULL) for v in s.vt}
        s.masks = []
        for k in range(n):
            for c in (0, 1):
                fixed = {k * w + j: c for j in range(w)}
                s.masks.append((k, c, cube_mask(s.V, fixed)))
    def tables(s, gates):
        wires = list(s.vt); FULL = s.FULL
        for op, a, b in gates:
            A = 0 if a == -1 else wires[a]; B = 0 if b == -1 else wires[b]; r = 0
            if op[0]: r |= (A ^ FULL) & (B ^ FULL)
            if op[1]: r |= (A ^ FULL) & B
            if op[2]: r |= A & (B ^ FULL)
            if op[3]: r |= A & B
            wires.append(r)
        return wires
    def live(s, gates, wires):
        V = s.V; pos = {}
        for i, t in enumerate(wires):
            c = min(t, t ^ s.FULL)
            if c in s.Fcs and c not in pos: pos[c] = i
        if len(pos) < len(s.Fcs): return None
        stack = list(pos.values()); seen = set()
        while stack:
            x = stack.pop()
            if x in seen: continue
            seen.add(x)
            if x >= V:
                _, a, b = gates[x - V]
                if a >= 0: stack.append(a)
                if b >= 0: stack.append(b)
        return seen
    def nonout_classes(s, wires, idxs):
        cl = {}
        for i in idxs:
            t = wires[i]; c = min(t, t ^ s.FULL)
            if c in s.triv or c in s.Fcs or c in cl: continue
            cl[c] = t
        return list(cl.values())
    def rls(s, gates, wires=None, live=True):
        """list of rl_no over the 2n (k,c); None if not a sorter family. live: restrict to cone of outputs."""
        if wires is None: wires = s.tables(gates)
        L = s.live(gates, wires) if live else None
        if live and L is None: return None
        if not live:
            cs = {min(t, t ^ s.FULL) for t in wires}
            if not s.Fcs <= cs: return None
        idxs = sorted(L) if live else range(len(wires))
        U = [s.FULL] + s.vt + s.nonout_classes(wires, idxs)
        d0 = rank(U)
        return [d0 - rank([u & M for u in U]) - s.w for _, _, M in s.masks], len(U) - 1 - s.V + len(s.Fcs)
    def score(s, gates):
        r = s.rls(gates)
        if r is None: return None
        rl, N = r
        return max(rl), sum(rl), N

def keys(c):
    return c['n'], c['w']

def load_gates(fn):
    c = load(fn)
    return c
