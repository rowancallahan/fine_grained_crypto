"""One-bit routing slice, E1 ranks.  mode 'free': any data bits, advice = any permutation (promise-free in data);
mode 'cons': data nondecreasing in pi-order (consistent with sorting).  out_r = x_{order[r]}.
usage: slice.py n mode s [timeout]  -> prints one line  SLICE n mode s STATUS time"""
import sys, itertools, time, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place import advice_bits
from exact import synth, check_synth
def problem(n, mode, enc='E1'):
    rows, outs = [], []
    for order in itertools.permutations(range(n)):
        rank = [0] * n
        for r, i in enumerate(order): rank[i] = r
        adv = advice_bits(enc, n, rank)
        for xs in itertools.product((0, 1), repeat=n):
            if mode == 'cons' and any(xs[order[r]] > xs[order[r + 1]] for r in range(n - 1)): continue
            bits = list(xs) + adv
            rows.append(sum(b << p for p, b in enumerate(bits))); outs.append([xs[order[r]] for r in range(n)])
    N = n + len(advice_bits(enc, n, list(range(n))))
    return N, rows, [[o[h] for o in outs] for h in range(n)]
if __name__ == '__main__':
    n, mode, s = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]); to = int(sys.argv[4]) if len(sys.argv) > 4 else 120
    sol = sys.argv[5] if len(sys.argv) > 5 else "cadical153"
    N, rows, T = problem(n, mode); t = time.time(); r = synth(N, rows, T, s, timeout=to, solver=sol)
    if r[0] == 'SAT': assert check_synth(N, rows, T, r[1], r[2])
    print("SLICE", n, mode, s, sol, r[0], round(time.time() - t, 1), json.dumps(r[1:]) if r[0] == 'SAT' else '', flush=True)
