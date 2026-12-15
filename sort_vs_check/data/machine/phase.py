"""Phase table: best verified sorter / checker vs n for fixed w (networks vs bucket/counting)."""
import json, math, sys
from circ import simplify, verify
import programs as P
import tricks as T
chk = lambda n, w: (n - 1) * (4 * w - 3) + (n - 2)
NS = [2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128]
rows = []
for w in range(1, 9):
    for n in NS:
        if n * w > 1024: continue
        cand = {}
        net = P.net_batcher(n)
        cand['net'] = P.sorter_net(n, w, net)
        if w == 1:
            cand['count'] = P.sorter_1bit_best(n)
        elif (1 << w) * n <= 20000:
            cand['bucket'] = T.build_bucket(n, w)[0]
        best = None
        for k, c in cand.items():
            s = simplify(c) if n * w <= 16 else c
            if best is None or s.size < best[1]: best = (k, s.size, s)
        how = verify(best[2], 'sort', n, w)
        r = dict(w=w, n=n, b_over_n=round(2 ** w / n, 3), best=best[0], size=best[1],
                 sizes={k: (simplify(c).size if n * w <= 16 else c.size) for k, c in cand.items()},
                 checker=chk(n, w), ratio=round(best[1] / chk(n, w), 3), verified=how)
        rows.append(r); print(json.dumps(r), flush=True)
json.dump(rows, open('phase.json', 'w'), indent=0)
