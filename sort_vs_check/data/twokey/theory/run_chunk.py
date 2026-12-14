#!/usr/bin/env python3
"""WARNING: cadical153 ignores sol.interrupt(), so --tmo is NOT enforced; wrap each call in `timeout` (hunt_all.sh does).
Cubed SAT for the open instance (3-bit keys): is there a family containing sort(2,3) outputs, s distinct non-trivial classes
(all used), with kills(Z(0,0)) <= 4?  Cubes: (s, forbid-config, nx, ny) = exact number of gates reading x resp. y (7 = '>=7').
forbid-config 'XPQ' (K=3 with E=0; swap symmetry halves it to nx<=ny) and 'XQ' (E=1, g=P-type; swap maps the Q-case to it, so only XQ needed).
Every call is capped at --tmo seconds of solver time.  A cube ends UNSAT (proved empty), SAT (COUNTEREXAMPLE, loud) or TIMEOUT (INCOMPLETE, loud).
usage: run_chunk.py --list                      print manifest (all cubes)
       run_chunk.py --chunk k --of K [--tmo 110] [--out DIR]   run cubes with index % K == k, write DIR/cube_<id>.json
       run_chunk.py --verify DIR               exit 1 unless every cube of the manifest has an UNSAT result file
"""
import sys, os, json, argparse, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
SMIN, SMAX = 19, 24
def manifest(smin=SMIN, smax=SMAX):
    cubes = []
    for s in range(smin, smax + 1):
        for forbid in ('XPQ', 'XQ'):
            for nx in range(1, 8):
                for ny in range(1, 8):
                    if forbid == 'XPQ' and nx > ny: continue
                    cubes.append({'id': f's{s}_{forbid}_x{nx}_y{ny}', 's': s, 'forbid': forbid, 'nx': nx, 'ny': ny})
    return cubes
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', action='store_true'); ap.add_argument('--chunk', type=int); ap.add_argument('--of', type=int)
    ap.add_argument('--tmo', type=int, default=110); ap.add_argument('--out', default=os.path.join(HERE, 'cubes_out'))
    ap.add_argument('--verify'); ap.add_argument('--smin', type=int, default=SMIN); ap.add_argument('--smax', type=int, default=SMAX)
    a = ap.parse_args(); cubes = manifest(a.smin, a.smax)
    if a.list:
        for i, c in enumerate(cubes): print(i, c['id'])
        print('total', len(cubes)); return 0
    if a.verify:
        bad = []
        for c in cubes:
            f = os.path.join(a.verify, f"cube_{c['id']}.json")
            if not os.path.exists(f): bad.append((c['id'], 'MISSING')); continue
            r = json.load(open(f))['result']
            if r != 'UNSAT': bad.append((c['id'], r))
        if bad:
            print('INCOMPLETE / NOT PROVED:', len(bad), 'of', len(cubes)); [print('  ', b) for b in bad]; return 1
        print('ALL', len(cubes), 'CUBES UNSAT'); return 0
    import adv_top, tk
    os.makedirs(a.out, exist_ok=True); rc = 0
    items = [i for i in tk.menu(3) if i['name'] == 'Z0=0']
    for idx, c in enumerate(cubes):
        if idx % a.of != a.chunk: continue
        t0 = time.time()
        res, circ, dt = adv_top.solve(3, c['s'], 4, items, a.tmo, forbid=list(c['forbid']), cube={'nx': c['nx'], 'ny': c['ny']}, symbrk=True)
        out = dict(c, result=res, solver_time=round(dt, 1), wall=round(time.time() - t0, 1), tmo=a.tmo)
        if circ: out['circuit'] = circ
        json.dump(out, open(os.path.join(a.out, f"cube_{c['id']}.json"), 'w'))
        print(c['id'], res, out['solver_time'], out['wall'], flush=True)
        if res == 'SAT': print('!!!!!! COUNTEREXAMPLE FOUND in cube', c['id'], '!!!!!!', flush=True); rc = 3
        if res == 'TIMEOUT': print('!!!!!! INCOMPLETE cube', c['id'], flush=True); rc = rc or 2
    return rc
if __name__ == '__main__': sys.exit(main())
