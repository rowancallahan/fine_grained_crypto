"""usage: run.py KIND n w s solver timeout -> one JSON line. Verifies SAT circuits on all inputs. SAT-checked, not a Lean proof."""
import sys, json, multiprocessing as mp
import enc

def verify(c):
    n, w, N = c['n'], c['w'], c['n']*c['w']
    T = enc.targets(c['kind'], n, w)
    for x in range(1 << N):
        v = [(x >> p) & 1 for p in range(N)]
        for j, k, tt in c['gates']:
            v.append(tt[2*v[j] + v[k]])
        assert [v[o] for o in c['outputs']] == [t[x] for t in T], x
    assert len(c['gates']) == c['size']

def work(q, a):
    q.put(enc.solve(*a))

if __name__ == '__main__':
    kind, n, w, s, solver, to = sys.argv[1], *map(int, sys.argv[2:5]), sys.argv[5], float(sys.argv[6])
    q = mp.Queue(); p = mp.Process(target=work, args=(q, (kind, n, w, s, solver, 2))); p.start()
    try:
        c, dt = q.get(timeout=to); res = 'SAT' if c else 'UNSAT'
        if c: verify(c)
    except Exception as e:
        assert type(e).__name__ == 'Empty'; c, dt, res = None, to, 'unknown'
    p.kill()
    print(json.dumps(dict(kind=kind, n=n, w=w, s=s, result=res, time=round(dt, 1), solver=solver, circuit=c)), flush=True)
