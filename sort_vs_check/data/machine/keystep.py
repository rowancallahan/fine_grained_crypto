"""Per-key increments of the best verified constructions at wide keys (w = 8, 16, 32),
against the KeyStep conjecture N(n+1,w) >= N(n,w) + 5w - 8 and its consequence
sorter(n,w) >= 6w + (n-3)(5w-8)."""
import json, sys
from circ import simplify, verify
import programs as P
import tricks as T

def best(n, w):
    cands = []
    for name in ('batcher', 'oddeven_transposition', 'insertion'):
        net = P.NETWORKS[name](n)
        cands.append((f'{name} network ({len(net)} comps), shared-xor 7w-3', P.sorter_net(n, w, net)))
    try:
        cands.append(('rank-and-route (tricks.build_rank)', T.build_rank(n, w)[0]))
    except Exception as e:
        print('rank failed', n, w, e, file=sys.stderr)
    out = None
    for note, c in cands:
        s = simplify(c) if n * w <= 16 else c
        if out is None or s.size < out[1].size:
            out = (note, s)
    how = verify(out[1], 'sort', n, w)
    return out[0], out[1].size, how

rows = []
for w in (8, 16, 32):
    prev = None
    for n in range(2, 17):
        note, size, how = best(n, w)
        conj = 6 * w + (n - 3) * (5 * w - 8) if n >= 3 else None
        inc = None if prev is None else size - prev
        rows.append(dict(n=n, w=w, size=size, note=note, verified=how, conj_lb=conj,
                         ratio=None if not conj else round(size / conj, 2), inc=inc,
                         inc_per_w=None if inc is None else round(inc / w, 2)))
        print(json.dumps(rows[-1]), flush=True)
        prev = size
json.dump(rows, open('keystep.json', 'w'), indent=0)
