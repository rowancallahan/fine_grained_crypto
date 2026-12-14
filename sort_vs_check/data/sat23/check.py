"""usage: check.py DIR -- FAILS unless every root cube is covered: UNSAT, or split with all children covered (recursively). Reports + verifies SAT circuits."""
import sys, json, os, cubes, run
d = sys.argv[1]; M = json.load(open(d + '/manifest.json')); cfg = M['config']; N = cfg['n'] * cfg['w']
res = {}
for fn in sorted(os.listdir(d + '/results')):
    for l in open(d + '/results/' + fn):
        r = json.loads(l); old = res.get(r['cube'])
        assert old is None or old['status'] == 'split' or r['status'] == old['status'], r['cube']
        if old is None or old['status'] == 'split': res[r['cube']] = r
sat = [r for r in res.values() if r['status'] == 'SAT']
for r in sat: run.verify(r['circuit']); print('SAT circuit verified:', r['cube'], json.dumps(r['circuit']))
def covered(pre):
    r = res.get(cubes.cid(pre))
    assert r is not None, 'MISSING cube ' + cubes.cid(pre)
    if r['status'] == 'split': return all(covered(c) for c in cubes.gen_prefixes(N, len(pre) + 1, cfg['extra'], start=pre))
    return r['status'] == 'UNSAT'
roots = list(cubes.gen_prefixes(N, cfg['k0'], cfg['extra'])); assert len(roots) == M['root_cubes']
ok = all(covered(p) for p in roots if True) if not sat else False
print('cubes recorded', len(res), '| roots', len(roots), '| SAT', len(sat))
assert sat or ok, 'NOT every cube UNSAT'
print('ALL CUBES UNSAT' if ok else 'SAT FOUND (circuit above)')
