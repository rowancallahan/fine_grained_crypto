"""usage: make_manifest.py DIR kind n w s k0 [solver] -- writes DIR/manifest.json (config + root cube count; cube list is regenerated deterministically)."""
import sys, json, os, cubes
d, kind, n, w, s, k0 = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:7])
solver = sys.argv[7] if len(sys.argv) > 7 else 'cadical195'
cfg = dict(kind=kind, n=n, w=w, s=s, k0=k0, extra=2, solver=solver)
cnt = sum(1 for _ in cubes.gen_prefixes(n*w, k0, 2))
os.makedirs(d, exist_ok=True)
json.dump(dict(config=cfg, root_cubes=cnt, note='cube ids are prefix strings j.k:code|...; roots = gen_prefixes(N,k0); see README.md'), open(d + '/manifest.json', 'w'), indent=1)
print(cnt, 'root cubes')
