"""Exact B2 sizes (SAT, repo encoder data/machine/exact.py) of the single jobs on 2-3 keys, w small.
usage: jobs_sat.py JOB n w [smin smax timeout]
JOB: eq (n=2 [a=b]) | le (n=2 [a<=b]) | lt | min | max | med (n=3, w output bits) |
     ord_E3 | ord_E1 | ord_E2 (n=3 order type, stable ties, encodings as data/external/place/place.py)
Key i bit j (j=0 LSB) = input wire i*w+j.  Timeout = unknown, never a bound."""
import sys, itertools, time, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'machine'))
from exact import synth, check_synth

def spec(job, n, w):
    rows, outs = [], []
    for xs in itertools.product(range(1 << w), repeat=n):
        bits = [(x >> j) & 1 for x in xs for j in range(w)]
        rows.append(sum(b << p for p, b in enumerate(bits)))
        order = sorted(range(n), key=lambda i: (xs[i], i)); rank = [0]*n
        for r, i in enumerate(order): rank[i] = r
        if job == 'eq': o = [int(xs[0] == xs[1])]
        elif job == 'le': o = [int(xs[0] <= xs[1])]
        elif job == 'lt': o = [int(xs[0] < xs[1])]
        elif job in ('min', 'max', 'med'):
            y = sorted(xs)[{'min': 0, 'med': 1, 'max': n-1}[job]]
            o = [(y >> j) & 1 for j in range(w)]
        elif job == 'ord_E3': o = [int(rank[i] > rank[j]) for i in range(n) for j in range(i+1, n)]
        elif job == 'ord_E1': o = [(rank[i] >> t) & 1 for i in range(n) for t in range(2)]
        elif job == 'ord_E2': o = [int(rank[i] == r) for i in range(n) for r in range(n)]
        else: raise ValueError(job)
        outs.append(o)
    return n*w, rows, [[o[h] for o in outs] for h in range(len(outs[0]))]

if __name__ == '__main__':
    job, n, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    smin = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    smax = int(sys.argv[5]) if len(sys.argv) > 5 else 40
    to = int(sys.argv[6]) if len(sys.argv) > 6 else 120
    N, rows, T = spec(job, n, w)
    for s in range(smin, smax+1):
        t = time.time(); r = synth(N, rows, T, s, timeout=to); dt = time.time()-t
        print(f'{job} n={n} w={w} s={s}: {r[0]} ({dt:.1f}s)', flush=True)
        if r[0] == 'SAT':
            assert check_synth(N, rows, T, r[1], r[2]); print('MIN', s); break
        if r[0] == 'TIMEOUT': print('UNKNOWN at', s, '(lower bound', s, 'proved by UNSAT at', s-1, ')'); break
