"""Hunt A: masked builders (lmadv chain/top) with per-item loss accounting restricted to a chosen subset of menu items.
usage: python3 hunt_masked.py mode n wp cap seed0 seed1 itemset [seconds]
itemset: top (Z0=0,Z0=1) | top0 (Z0=0 only) | top1 | bot (Z{wp-1}=0,1) | layer<j> | all
Reports, for each successful build: kills of every Z item (verified by lm.Ctx.report = exact sorter check + kills from scratch)."""
import sys, os, time, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'layermenu'))
import lmadv, lm
from kadv_all import to_circuit

def pick(items, spec, wp):
    if spec == 'all': return items
    def f(it):
        if it['type'] != 'Z': return False
        j = it['j']; c = int(it['name'].split('=')[1])
        if spec == 'top': return j == 0
        if spec == 'top0': return j == 0 and c == 0
        if spec == 'top1': return j == 0 and c == 1
        if spec == 'bot': return j == wp - 1
        if spec.startswith('layer'): return j == int(spec[5:])
        return False
    return [it for it in items if f(it)]

if __name__ == '__main__':
    mode = sys.argv[1]; n, wp, cap, s0, s1 = map(int, sys.argv[2:7]); spec = sys.argv[7]; tl = float(sys.argv[8]) if len(sys.argv) > 8 else 100
    full = lm.Ctx(n, wp); sub = pick(full.items, spec, wp)
    t0 = time.time(); ok = fail = 0; errs = {}; res = []
    for seed in range(s0, s1):
        if time.time() - t0 > tl: break
        try: F, outs = lmadv.build(mode, n, wp, sub, cap, seed)
        except (RuntimeError, AssertionError, ValueError, IndexError, KeyError) as e:
            fail += 1; k = repr(e)[:30]; errs[k] = errs.get(k, 0) + 1; continue
        try:
            c = to_circuit(F, outs); r = full.report(c)
        except AssertionError: fail += 1; errs['notsorter'] = errs.get('notsorter', 0) + 1; continue
        ok += 1
        zk = {it['name']: k for it, k in zip(full.items, r['ks']) if it['type'] == 'Z'}
        res.append((seed, r['N'], zk))
        json.dump(c, open(os.path.join(HERE, 'hunt_%s_%d_%d_%s_cap%d_s%d.json' % (mode, n, wp, spec, cap, seed)), 'w'))
    print(f'{mode} ({n},{wp}) cap={cap} items={spec}({len(sub)}) seeds {s0}-{s1}: built {ok} failed {fail} {errs} t={time.time()-t0:.0f}s')
    for seed, N, zk in res: print('   seed', seed, 'N', N, 'Z kills', zk)
