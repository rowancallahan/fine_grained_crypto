"""PLACE(n,w) exact B2 synthesis with don't-cares off the promise.
Inputs: n w-bit keys (key i bit j, j=0 LSB, = wire i*w+j) then advice bits.  Promise: advice encodes pi that sorts x
(stable: rank by (key,index); mode 'any': every consistent pi on ties).  Output: sorted keys, bit-for-bit.
Encodings: E1 rank-per-key in ceil(log2 n) bits, E2 one-hot n x n (P[i][r]=1 iff key i has rank r), E3 pairwise bits c_ij=[x_i>x_j] i<j.
usage: python3 place.py n w ENC [mode] [smin] [smax] [timeout]"""
import sys, itertools, time, json, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'machine'))
from exact import synth, check_synth

def advice_bits(enc, n, perm):
    """perm[i] = rank of key i. returns list of advice bits"""
    if enc == 'E1':
        b = max(1, (n - 1).bit_length()); return [(perm[i] >> t) & 1 for i in range(n) for t in range(b)]
    if enc == 'E2': return [int(perm[i] == r) for i in range(n) for r in range(n)]
    if enc == 'E3': return [int(perm[i] > perm[j]) for i in range(n) for j in range(i + 1, n)]
    raise ValueError(enc)

def problem(n, w, enc, mode='stable'):
    rows, outs = [], []
    for xs in itertools.product(range(1 << w), repeat=n):
        if mode == 'stable': perms = [tuple(sorted(range(n), key=lambda i: (xs[i], i)))]   # order[r]=i
        else: perms = [p for p in itertools.permutations(range(n)) if all(xs[p[r]] <= xs[p[r + 1]] for r in range(n - 1))]
        for order in perms:
            rank = [0] * n
            for r, i in enumerate(order): rank[i] = r
            bits = [(x >> j) & 1 for x in xs for j in range(w)] + advice_bits(enc, n, rank)
            rows.append(sum(b << p for p, b in enumerate(bits)))
            ys = sorted(xs); outs.append([(y >> j) & 1 for y in ys for j in range(w)])
    N = n * w + len(advice_bits(enc, n, list(range(n))))
    T = [[o[h] for o in outs] for h in range(n * w)]
    return N, rows, T

def minimize(n, w, enc, mode='stable', smin=0, smax=40, timeout=120):
    N, rows, T = problem(n, w, enc, mode); res = []
    for s in range(smin, smax + 1):
        t = time.time(); r = synth(N, rows, T, s, timeout=timeout)
        dt = time.time() - t; print(f'  PLACE({n},{w}) {enc} {mode} s={s}: {r[0]} ({dt:.1f}s)', flush=True)
        res.append((s, r[0], round(dt, 1)))
        if r[0] == 'SAT':
            assert check_synth(N, rows, T, r[1], r[2]); return s, r, res
        if r[0] == 'TIMEOUT': return None, r, res
    return None, None, res

if __name__ == '__main__':
    n, w, enc = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    mode = sys.argv[4] if len(sys.argv) > 4 else 'stable'
    smin = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    smax = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    to = int(sys.argv[7]) if len(sys.argv) > 7 else 120
    s, r, res = minimize(n, w, enc, mode, smin, smax, to)
    print('RESULT', n, w, enc, mode, 'min' if s is not None else 'none', s, json.dumps(res))
    if s is not None:
        os.makedirs('circuits', exist_ok=True)
        json.dump({'n': n, 'w': w, 'enc': enc, 'mode': mode, 's': s, 'gates': r[1], 'outputs': r[2]}, open(f'circuits/place_{n}_{w}_{enc}_{mode}.json', 'w'))
