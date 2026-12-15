"""PLACE(3,w) gate-elimination support: promise-respecting slice routing, exact SAT.
Reduction (E1 advice, rank bits r_i = 2 bits per key): substitute the top 2 bits of key i by the advice wires of rank(i)
(a literal substitution, promise holds, order fixed by top bits, outputs' top bits are constants).  The restricted function is
m-slice ROUTE: out^(j)_r = x^(j)_{pi^-1(r)}, advice = pi (6 valid patterns), low bits free.
usage: place3.py n m ENC permset smin smax timeout [free]
  n keys (2|3), m slices, ENC E1|E2|E3, permset = 'all' or comma list of perms as rank tuples e.g. 012,102
  free: add all E2+E3 control wires as extra inputs (controls are free): marginal data-gate cost."""
import sys, itertools, time, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place import advice_bits
from exact import synth, check_synth

def problem(n, m, enc, perms=None, free=False):
    allp = list(itertools.permutations(range(n)))      # order[r] = key at rank r
    if perms is not None: allp = [p for p in allp if ''.join(map(str, p)) in perms]
    rows, outs = [], []
    for xs in itertools.product((0, 1), repeat=n * m):
        for order in allp:
            rank = [0] * n
            for r, i in enumerate(order): rank[i] = r
            ctrl = advice_bits(enc, n, rank)
            if free: ctrl = ctrl + advice_bits('E2', n, rank) + advice_bits('E3', n, rank) + [int(tuple(order) == q) for q in itertools.permutations(range(n))]
            bits = list(xs) + ctrl
            rows.append(sum(b << p for p, b in enumerate(bits)))
            outs.append([xs[j * n + order[r]] for j in range(m) for r in range(n)])
    N = n * m + len(ctrl)
    return N, rows, [[o[h] for o in outs] for h in range(n * m)]

if __name__ == '__main__':
    n, m, enc, ps = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    smin, smax, to = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    free = len(sys.argv) > 8 and sys.argv[8] == 'free'
    perms = None if ps == 'all' else set(ps.split(','))
    N, rows, T = problem(n, m, enc, perms, free)
    for s in range(smin, smax + 1):
        t = time.time(); r = synth(N, rows, T, s, timeout=to, solver=os.environ.get('SV','cadical153')); dt = time.time() - t
        print(f'ROUTE n={n} m={m} {enc} perms={ps} free={free} s={s}: {r[0]} ({dt:.1f}s)', flush=True)
        if r[0] == 'SAT':
            assert check_synth(N, rows, T, r[1], r[2]); print('RESULT min', s); break
        if r[0] == 'TIMEOUT': print('RESULT timeout', s); break
