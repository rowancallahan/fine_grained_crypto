"""Exact B2 size (SAT, don't-cares off promise) of the restricted residual problems at n=4, w=2 (one low data bit/key):
  R1: pairs (0,1),(2,3) with free swap bits s0,s1 (top key bit = s, partner = NOT s, advice top bit = key top bit),
  R0: s0=s1=0 (direct sum of two PLACE(2,1)), R1a: only s0 free (s1=0).
Free inputs: s's, low key bits l0..l3, low advice bits a0..a3 (rank within class).  Outputs: sorted low bits of lower class, upper class.
usage: python3 residual_exact.py [smax] [timeout]"""
import sys, os, itertools, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'machine'))
from exact import synth, check_synth
def family(svars):   # svars: list of free pair indices; other pairs have s=0
    rows, outs = [], []
    for s in itertools.product((0, 1), repeat=len(svars)):
        sv = [0, 0]
        for p, v in zip(svars, s): sv[p] = v
        top = [sv[0], 1 - sv[0], sv[1], 1 - sv[1]]
        for l in itertools.product((0, 1), repeat=4):
            lows = [k for k in range(4) if top[k] == 0]; ups = [k for k in range(4) if top[k] == 1]
            def orders(cls):
                return [o for o in itertools.permutations(cls) if all(l[o[i]] <= l[o[i + 1]] for i in range(len(o) - 1))]
            for oL in orders(lows):
                for oU in orders(ups):
                    a = [0] * 4
                    for r, k in enumerate(oL): a[k] = r
                    for r, k in enumerate(oU): a[k] = r
                    bits = list(s) + list(l) + a
                    rows.append(sum(b << p for p, b in enumerate(bits)))
                    outs.append([l[k] for k in oL] + [l[k] for k in oU])
    N = len(svars) + 8
    return N, rows, [[o[h] for o in outs] for h in range(4)]
if __name__ == '__main__':
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 14; to = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    for name, sv in (('R0 (s=0)', []), ('R1a (s0 free)', [0]), ('R1 (s0,s1 free)', [0, 1])):
        N, rows, T = family(sv); res = None
        for s in range(0, smax + 1):
            t = time.time(); r = synth(N, rows, T, s, timeout=to)
            print(f'{name}: rows={len(rows)} N={N} s={s}: {r[0]} ({time.time()-t:.1f}s)', flush=True)
            if r[0] == 'SAT': assert check_synth(N, rows, T, r[1], r[2]); res = s; break
            if r[0] == 'TIMEOUT': break
        print('RESULT', name, 'min' if res is not None else 'lower bound >', res if res is not None else s - 1, flush=True)
