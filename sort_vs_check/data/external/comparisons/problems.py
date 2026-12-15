"""Problems: python3 problems.py NAME w [s]  -> prints SAT/UNSAT for size s (or minimizes from s0 up). Run under `timeout 120`."""
import sys, itertools, json
from synth import *
import synth2
def keys(w, n):
    return list(itertools.product(range(1 << w), repeat=n))
def bits(v, w): return [(v >> (w - 1 - j)) & 1 for j in range(w)]
def problem(name, w):
    if name == 'CMP':      # [a<b]
        K = keys(w, 2); f = lambda k: [int(k[0] < k[1])]
    elif name == 'CMPLE':
        K = keys(w, 2); f = lambda k: [int(k[0] <= k[1])]
    elif name == 'DISJ2':  # [a<b],[c<d]
        K = keys(w, 4); f = lambda k: [int(k[0] < k[1]), int(k[2] < k[3])]
    elif name == 'SHARE2': # [a<b],[a<c]
        K = keys(w, 3); f = lambda k: [int(k[0] < k[1]), int(k[0] < k[2])]
    elif name == 'SHARE2B':# [a<b],[b<c] (chain)
        K = keys(w, 3); f = lambda k: [int(k[0] < k[1]), int(k[1] < k[2])]
    elif name in ('ORDER3', 'ORDER3LE', 'ORDER3D'):
        K = keys(w, 3)
        if name == 'ORDER3D': K = [k for k in K if len(set(k)) == 3]
        op = (lambda x, y: x <= y) if name == 'ORDER3LE' else (lambda x, y: x < y)
        f = lambda k: [int(op(k[0], k[1])), int(op(k[0], k[2])), int(op(k[1], k[2]))]
    elif name.startswith('X'):  # extra gates: ORDER3 given inputs a,b,c AND sorted s0,s1,s2 (as extra input wires)
        base = name[1:]; K = keys(w, 3)
        if base.endswith('D'): K = [k for k in K if len(set(k)) == 3]
        op = (lambda x, y: x <= y) if 'LE' in base else (lambda x, y: x < y)
        f = lambda k: [int(op(k[0], k[1])), int(op(k[0], k[2])), int(op(k[1], k[2]))]
        rows = []; T = [[] for _ in range(3)]
        for k in K:
            r = sum((bits(v, w) for v in k), []) + sum((bits(v, w) for v in sorted(k)), [])
            rows.append(tuple(r))
            for h, b in enumerate(f(k)): T[h].append(b)
        return rows, T
    rows = [tuple(sum((bits(v, w) for v in k), [])) for k in K]
    T = [[f(k)[h] for k in K] for h in range(len(f(K[0])))]
    return rows, T
if __name__ == '__main__':
    name, w = sys.argv[1], int(sys.argv[2]); rows, T = problem(name, w)
    if len(sys.argv) > 3:
        s = int(sys.argv[3]); r = (synth2.solve if len(sys.argv)<5 else solve)(rows, T, s); print(name, w, s, 'SAT' if r else 'UNSAT', json.dumps(r) if r else '')
    else:
        s, r = minimize(rows, T); print(name, w, 'MIN', s, json.dumps(r))
