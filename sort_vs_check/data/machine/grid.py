"""Build best constructed CHECK/SORT circuits over the grid, optionally improve by SAT window
resynthesis, verify, and write circuits/, best.jsonl (one line per cell) .

usage: grid.py [resynth_seconds_per_cell] [max_N_for_resynth]"""
import json, os, sys, time
from circ import Circ, simplify, verify
import programs as P
from resynth import resynth

HERE = os.path.dirname(os.path.abspath(__file__))
KS = [1, 2, 3, 4, 8]
NS = range(2, 9)
CELLS = [(n, k) for k in KS for n in NS] + [(n, 8) for n in range(9, 21)] + [(n, 1) for n in range(9, 17)] + [(n, k) for k in (16, 32) for n in range(2, 9)]


def candidates(kind, n, w):
    out = []
    if kind == 'check':
        out.append(('ripple comparators + AND chain', P.checker_ripple(n, w)))
        if w == 2:
            out.append(('CheckerTwo 9-gate double-comparison blocks', P.checker_k2(n)))
        return out
    for name in ('batcher', 'bubble', 'insertion', 'oddeven_transposition'):
        net = P.NETWORKS[name](n)
        assert P.check_network(net, n) if n <= 12 else True
        comp = 'AND/OR' if w == 1 else ('SAT-optimal SORT(2,2) box' if w == 2 else 'tie-trick 7w-4 (cmpx_tie)')
        out.append((f'{name} network ({len(net)} comparators), {comp}', P.sorter_net(n, w, net)))
    if 2 <= w <= 4 and n * (1 << w) <= 4096:
        import tricks
        out.append(('bucket: per-value indicators [key >= v], one 1-bit sort each, XOR decode (tricks.py)', tricks.build_bucket(n, w)[0]))
    if w == 1:
        out.append(('full-adder recursion (parity chain + thermometer of carries)', P.sorter_1bit_fa(n)))
        out.append(('best of networks / FA recursion / pair-merge recursion per level', P.sorter_1bit_best(n)))
        out.append(('full/half-adder column compression + threshold decoding', P.sorter_1bit_counting(n)))
    return out


def best_cell(args):
    kind, n, w, rs_secs, rs_maxN = args
    best = None
    log = []
    for note, c in candidates(kind, n, w):
        raw = c.size
        s = simplify(c)
        how = verify(s, kind, n, w)
        log.append((note, raw, s.size))
        if best is None or s.size < best[1].size:
            best = (note, s, how)
    note, c, how = best
    if rs_secs and n * w <= rs_maxN:
        t_end = time.time() + rs_secs
        seed = 0
        while time.time() < t_end:
            d = resynth(c, kind, n, w, K=10, maxin=8, tries=60, timeout=20, seed=seed, deadline=t_end)
            seed += 1
            if d.size < c.size:
                c = d
                note = best[0] + ' + SAT window resynthesis'
        how = verify(c, kind, n, w)
    return {'kind': kind, 'n': n, 'k': w, 'size': c.size, 'note': note, 'verified': how,
            'candidates': log, 'circuit': c.to_json(kind, n, w)}


def run_cell_subprocess(job):
    """resynthesis forks solver processes, so each cell runs in its own (non-daemon) process"""
    import subprocess
    kind, n, k, rs_secs, rs_maxN = job
    r = subprocess.run([sys.executable, __file__, '--cell', kind, str(n), str(k), str(rs_secs), str(rs_maxN)],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr[-2000:]
    return json.loads(r.stdout.strip().splitlines()[-1])


def main():
    if sys.argv[1:2] == ['--cell']:
        kind, n, k, secs, mx = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
        print(json.dumps(best_cell((kind, n, k, secs, mx))))
        return
    rs_secs = float(sys.argv[1]) if len(sys.argv) > 1 else 0
    rs_maxN = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    jobs = [(kind, n, k, rs_secs, rs_maxN) for (n, k) in CELLS for kind in ('check', 'sort')]
    jobs.sort(key=lambda j: j[1] * j[2])
    os.makedirs(os.path.join(HERE, 'circuits'), exist_ok=True)
    out = open(os.path.join(HERE, os.environ.get('OUT', 'best.jsonl')), 'w')
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(int(os.environ.get('POOL', 4))) as pool:
        for r in pool.map(run_cell_subprocess, jobs):
            fn = os.path.join(HERE, 'circuits', f"{r['kind']}_{r['n']}_{r['k']}.json")
            old = json.load(open(fn)) if os.path.exists(fn) else None
            if old is None or r['circuit']['size'] <= old['size']:
                json.dump(r['circuit'], open(fn, 'w'))
            out.write(json.dumps({k: v for k, v in r.items() if k != 'circuit'}) + '\n'); out.flush()
            print(r['kind'], r['n'], r['k'], r['size'], r['verified'], r['note'], flush=True)


if __name__ == '__main__':
    main()
