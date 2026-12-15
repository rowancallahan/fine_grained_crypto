"""long resynthesis: rs2.py kind n seconds K maxin seed0 -> runs/rs2_kind_n.json (only if improved)"""
import sys, json, time
import programs as P
from circ import simplify, verify, Circ
from resynth import resynth
kind, n, secs, K, mi, s0 = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
fn = f'circuits/{kind}_{n}_2.json'
base = simplify(P.checker_k2(n)) if kind == 'check' else simplify(P.sorter_net(n, 2, P.NETWORKS['batcher'](n)))
try: ex = Circ.from_json(json.load(open(fn)))
except Exception: ex = None
c = ex if ex is not None and ex.size < base.size else base
print('start', c.size, flush=True)
end = time.time() + secs; seed = s0
while time.time() < end:
    d = resynth(c, kind, n, 2, K=K, maxin=mi, tries=40, timeout=30, seed=seed, deadline=end); seed += 1
    if d.size < c.size:
        c = d; verify(c, kind, n, 2); print('improved', c.size, flush=True)
        json.dump(c.to_json(kind, n, 2), open(f'runs/rs2_{kind}_{n}_{s0}.json', 'w'))
print('final', c.size, 'verify', verify(c, kind, n, 2), flush=True)
