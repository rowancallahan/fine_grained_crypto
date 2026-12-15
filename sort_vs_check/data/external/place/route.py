"""ROUTE(n,E): one data bit per key, advice = ANY permutation (no sorting promise).  out_r = x_{order[r]}.
Per-bit cost R(n,E); PLACE(n,w) <= w*R(n,E) (bitwise independent).  usage: route.py n ENC [smin smax timeout]"""
import sys, itertools, time, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place import advice_bits
from exact import synth, check_synth
def problem(n, enc):
    rows, outs = [], []
    for xs in itertools.product((0, 1), repeat=n):
        for order in itertools.permutations(range(n)):
            rank = [0] * n
            for r, i in enumerate(order): rank[i] = r
            if enc == 'E3':   # c_ij consistent with order: only valid tournaments
                pass
            bits = list(xs) + advice_bits(enc, n, rank)
            rows.append(sum(b << p for p, b in enumerate(bits))); outs.append([xs[order[r]] for r in range(n)])
    N = n + len(advice_bits(enc, n, list(range(n))))
    return N, rows, [[o[h] for o in outs] for h in range(n)]
if __name__ == '__main__':
    n, enc = int(sys.argv[1]), sys.argv[2]
    smin = int(sys.argv[3]) if len(sys.argv) > 3 else 0; smax = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    to = int(sys.argv[5]) if len(sys.argv) > 5 else 120
    N, rows, T = problem(n, enc)
    for s in range(smin, smax + 1):
        t = time.time(); r = synth(N, rows, T, s, timeout=to); dt = time.time() - t
        print(f'  ROUTE({n}) {enc} s={s}: {r[0]} ({dt:.1f}s)', flush=True)
        if r[0] == 'SAT':
            assert check_synth(N, rows, T, r[1], r[2]); print('RESULT', n, enc, s, json.dumps(r[1:])); break
        if r[0] == 'TIMEOUT': print('RESULT', n, enc, 'timeout at', s); break
