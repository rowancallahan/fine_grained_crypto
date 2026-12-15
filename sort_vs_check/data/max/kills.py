#!/usr/bin/env python3
"""Key-fix gate elimination on exactly optimal MAX circuits: enumerate optimal circuits (SAT, blocking on structure),
fix key i := 0^w, count gates killed = constant after substitution or dead (not in the cone of the outputs);
'+merge' also counts gates whose function on the subcube duplicates an earlier live wire / input.
Per cell: min over enumerated circuits of (max over keys i of kill).  Threshold to beat: 5w+1 (NAND) / 4w-1 (B2).
usage: kills.py basis n w s [maxsol]"""
import sys, json, itertools
from maxsat import Inst, simulate, keyvals

def kill(basis, n, w, gates, outs, key):
    N = n*w; fixed = {key*w + j: 0 for j in range(w)}
    free = [p for p in range(N) if p not in fixed]; R = 1 << len(free)
    # truth tables on the subcube as ints over R rows
    full = (1 << R) - 1; tt = {}
    for p in range(N):
        if p in fixed: tt[p] = 0
        else:
            idx = free.index(p); tt[p] = sum(1 << r for r in range(R) if (r >> idx) & 1)
    cnst = {p: True for p in fixed}
    for gi, (a, b, op) in enumerate(gates):
        k = N + gi
        if basis == 'nand': op = [1, 1, 1, 0]
        t = 0
        for r in range(R):
            va = (tt[a] >> r) & 1; vb = (tt[b] >> r) & 1
            t |= op[2*va+vb] << r
        tt[k] = t
        # constant by propagation (structural): a gate is constant iff its table is constant given constant inputs
        ca, cb = cnst.get(a, False), cnst.get(b, False)
        if t in (0, full) and (ca or cb or t in (0, full)): cnst[k] = True if (t in (0, full)) else False
    # dead: cone of outputs, skipping constant wires (a constant output is not computed by a gate)
    live = set(); stack = [o for o in outs if not cnst.get(o, False)]
    while stack:
        x = stack.pop()
        if x in live or x < N: continue
        live.add(x); a, b, _ = gates[x-N]
        for y in (a, b):
            if y >= N and not cnst.get(y, False): stack.append(y)
    k1 = len(gates) - len(live)
    seen = {tt[p] for p in free}; k2 = 0; seen_f = set(seen)
    for gi in range(len(gates)):
        x = N + gi
        if x in live:
            if tt[x] in seen_f or tt[x] in (0, full): k2 += 1
            else: seen_f.add(tt[x])
    return k1, len(gates) - len(live) + k2

def enum(basis, n, w, s, maxsol):
    inst = Inst(basis, n, w, s)
    for r in range(1 << (n*w)): inst.add_row(r)
    sols = []
    while len(sols) < maxsol:
        res = inst.solve()
        if res is None: break
        gates, outs = res; assert simulate(n, w, gates, outs)
        sols.append((gates, outs))
        N = inst.N
        inst.sol.add_clause([-inst.SA[N+gi, a] for gi, (a, b, _) in enumerate(gates)] + [-inst.SB[N+gi, b] for gi, (a, b, _) in enumerate(gates)] if False else
                            [-lit for gi, (a, b, op) in enumerate(gates) for lit in (inst.SA[N+gi, a], inst.SB[N+gi, b])])
    return sols

if __name__ == '__main__':
    basis, n, w, s = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    maxsol = int(sys.argv[5]) if len(sys.argv) > 5 else 40
    sols = enum(basis, n, w, s, maxsol); best = None; allk = []
    for gates, outs in sols:
        ks = [kill(basis, n, w, gates, outs, i) for i in range(n)]
        mx = (max(k[0] for k in ks), max(k[1] for k in ks)); allk.append(mx)
    out = {'basis': basis, 'n': n, 'w': w, 's': s, 'num_circuits': len(sols),
           'kill_min_over_circuits_max_over_keys': min(k[0] for k in allk) if allk else None,
           'kill_merge_min_max': min(k[1] for k in allk) if allk else None,
           'kill_max_max': max(k[0] for k in allk) if allk else None, 'thresh': 5*w+1 if basis == 'nand' else 4*w-1}
    print(json.dumps(out), flush=True)
