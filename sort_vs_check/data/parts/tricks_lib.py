"""Shared helpers for TRICKS.md: B2 circuits as (a, b, op4) lists, wire t -> n*w + t, op index 2*va+vb.
Keys: key i bit j = input i*w+j, bit 0 = MSB.  Outputs: key i bit j = outputs[i*w+j] (ascending)."""
import json, itertools, os
import numpy as np
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
def load_machine(n, w, kind='sort'):
    c = json.load(open(os.path.join(ROOT, 'machine/circuits/%s_%d_%d.json' % (kind, n, w))))
    return n, w, [tuple(g[:2]) + (tuple(g[2]),) for g in c['gates']], c['outputs']
def sort_net(n, comps, w=1):
    """w=1 comparator network; each comparator = AND (min), OR (max). returns circuit."""
    wires = list(range(n)); gates = []; base = n
    for (i, j) in comps:
        gates.append((wires[i], wires[j], (0, 0, 0, 1))); gates.append((wires[i], wires[j], (0, 1, 1, 1)))
        wires[i], wires[j] = base + len(gates) - 2, base + len(gates) - 1
    return n, 1, gates, wires
AND, OR = (0, 0, 0, 1), (0, 1, 1, 1)
def smallcases():
    out = {}
    out['sort31'] = (3, 1, [(1, 2, AND), (1, 2, OR), (0, 4, AND), (0, 4, OR), (3, 5, AND), (3, 5, OR)], [7, 8, 6])
    # sort41 in SmallCases.lean: gate k -> wire 4+k
    g = [(0,2,AND),(0,2,OR),(1,3,AND),(1,3,OR),(4,6,AND),(4,6,OR),(5,7,AND),(5,7,OR),(9,10,AND),(9,10,OR)]
    out['sort41'] = (4, 1, g, [8, 12, 13, 11])
    out['net5_9'] = sort_net(5, [(0,1),(3,4),(2,4),(2,3),(0,3),(0,2),(1,4),(1,3),(1,2)])
    return out
def tables(n, w, gates, rest=None):
    """rest: dict input->const (restriction); free inputs enumerated. returns (free_vars, list of truth arrays over wires)."""
    N = n * w; rest = rest or {}
    free = [i for i in range(N) if i not in rest]
    R = 1 << len(free); r = np.arange(R)
    cols = []
    for i in range(N):
        if i in rest: cols.append(np.full(R, rest[i], np.uint8))
        else: cols.append(((r >> free.index(i)) & 1).astype(np.uint8))
    for a, b, op in gates:
        A, B = cols[a], cols[b]
        cols.append(np.array(op, np.uint8)[2 * A + B])
    return free, cols
def keyval(bits): return sum(b << (len(bits) - 1 - j) for j, b in enumerate(bits))
def verify_sort(n, w, gates, outs):
    free, cols = tables(n, w, gates)
    R = 1 << (n * w)
    for x in range(R):
        ks = [keyval([(x >> free.index(i * w + j)) & 1 for j in range(w)]) for i in range(n) for _ in [0]] if False else None
    r = np.arange(R)
    ks = [sum(cols[i * w + j].astype(np.int64) << (w - 1 - j) for j in range(w)) for i in range(n)]
    S = np.sort(np.stack(ks), axis=0)
    for i in range(n):
        for j in range(w):
            if not np.array_equal(cols[outs[i * w + j]], (S[i] >> (w - 1 - j)) & 1): return False
    return True
if __name__ == '__main__':
    for k, (n, w, g, o) in smallcases().items(): print(k, n, w, len(g), verify_sort(n, w, g, o))
    for n in (2, 3, 4):
        for w in (1, 2, 3):
            if n * w <= 16:
                nn, ww, g, o = load_machine(n, w); print('machine', n, w, len(g), verify_sort(nn, ww, g, o))
