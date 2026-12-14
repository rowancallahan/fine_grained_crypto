"""bucket sort crossover beyond n=16 (vs Batcher and (4w-1)ceil(log2 n!))"""
import json, math
import tricks as T, programs as P
from circ import simplify, verify
out = {}
for w in (2, 3, 4, 5, 6):
    for n in (16, 20, 24, 32, 48, 64, 96, 128):
        c, _ = T.build_bucket(n, w); s = simplify(c); verify(s, 'sort', n, w)
        bat = len(P.net_batcher(n)) * T.cmpx_cost(w); lb = T.lb_cost(n, w)
        out[f'{n}/{w}'] = dict(bucket=s.size, batcher=bat, lb=lb, checker=T.checker_cost(n, w))
        print(n, w, out[f'{n}/{w}'], flush=True)
json.dump(out, open('tricks_ext.json', 'w'), indent=0)
