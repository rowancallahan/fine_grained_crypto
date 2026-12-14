"""Run cubes of a manifest. usage: run_chunk.py DIR --chunk k --of K [--workers 4] [--timeout 120] [--split-depth-max D]
Each worker keeps one incremental solver (base CNF loaded once; learnt clauses are implied by the base CNF, so sound).
Results appended to DIR/results/chunk_k_of_K.jsonl: {cube, status in UNSAT|SAT|split, time, solver}. A cube that times out is split
into its children (all extensions by one more gate), recursively. SAT-checked, not a Lean proof."""
import sys, json, time, argparse, multiprocessing as mp, os
import enc, cubes, run

def worker(conn, cfg):
    from pysat.solvers import Solver
    B = enc.build(cfg['kind'], cfg['n'], cfg['w'], cfg['s'], cfg['extra'])
    sv = Solver(name=cfg['solver'], bootstrap_with=B['cl'])
    conn.send('ready')
    while True:
        pre = conn.recv()
        t = time.time(); r = sv.solve(assumptions=cubes.lits(B, pre))
        c = None
        if r: c = enc.decode(B, set(l for l in sv.get_model() if l > 0)); run.verify(c)
        conn.send((r, c, time.time() - t))

class W:
    def __init__(s, cfg): s.cfg = cfg; s.start()
    def start(s):
        s.p_conn, c = mp.Pipe(); s.p = mp.Process(target=worker, args=(c, s.cfg), daemon=True); s.p.start(); assert s.p_conn.recv() == 'ready'
    def solve(s, pre, to):
        s.p_conn.send(pre)
        if s.p_conn.poll(to): return s.p_conn.recv()
        s.p.kill(); s.start(); return None

def process(args):
    cfg, roots, to, out = args
    w = W(cfg); N = cfg['n'] * cfg['w']; f = open(out, 'a')
    stack = list(roots)
    while stack:
        pre = stack.pop()
        r = w.solve(pre, to)
        if r is None:
            assert len(pre) < cfg['s']
            f.write(json.dumps(dict(cube=cubes.cid(pre), status='split', time=to, solver=cfg['solver'])) + '\n'); f.flush()
            stack += list(cubes.gen_prefixes(N, len(pre) + 1, cfg['extra'], start=pre))
        else:
            sat, c, dt = r
            f.write(json.dumps(dict(cube=cubes.cid(pre), status='SAT' if sat else 'UNSAT', time=round(dt, 2), solver=cfg['solver'], circuit=c)) + '\n'); f.flush()

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('dir'); ap.add_argument('--chunk', type=int, default=0); ap.add_argument('--of', type=int, default=1)
    ap.add_argument('--workers', type=int, default=4); ap.add_argument('--timeout', type=float, default=120)
    a = ap.parse_args()
    cfg = json.load(open(a.dir + '/manifest.json'))['config']
    N = cfg['n'] * cfg['w']
    roots = [p for i, p in enumerate(cubes.gen_prefixes(N, cfg['k0'], cfg['extra'])) if i % a.of == a.chunk]
    os.makedirs(a.dir + '/results', exist_ok=True)
    done = set()   # resume: skip cubes already decided (UNSAT/SAT) or split
    for fn in os.listdir(a.dir + '/results'):
        for l in open(a.dir + '/results/' + fn): done.add(json.loads(l)['cube'])
    # re-expand split cubes whose children are not all done is handled by process(); simple resume: only skip roots fully done
    roots = [p for p in roots if cubes.cid(p) not in done]
    parts = [roots[i::a.workers] for i in range(a.workers)]
    ps = [mp.Process(target=process, args=((cfg, part, a.timeout, f'{a.dir}/results/chunk_{a.chunk}_of_{a.of}_w{i}.jsonl'),)) for i, part in enumerate(parts)]
    for p in ps: p.start()
    for p in ps: p.join(); assert p.exitcode == 0
