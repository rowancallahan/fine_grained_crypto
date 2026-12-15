"""Same as residual_exact.py but n=4, w=3 (two low data bits per key, advice low bit): R0 (s=0), R1a (s0 free).
usage: python3 residual_exact_w3.py smin smax timeout"""
import sys, os, itertools, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'machine'))
from exact import synth, check_synth
def family(svars, wl=2):
    rows, outs = [], []
    for s in itertools.product((0, 1), repeat=len(svars)):
        sv = [0, 0]
        for p, v in zip(svars, s): sv[p] = v
        top = [sv[0], 1 - sv[0], sv[1], 1 - sv[1]]
        for l in itertools.product(range(1 << wl), repeat=4):
            lows = [k for k in range(4) if top[k] == 0]; ups = [k for k in range(4) if top[k] == 1]
            orders = lambda cls: [o for o in itertools.permutations(cls) if all(l[o[i]] <= l[o[i + 1]] for i in range(len(o) - 1))]
            for oL in orders(lows):
                for oU in orders(ups):
                    a = [0] * 4
                    for r, k in enumerate(oL): a[k] = r
                    for r, k in enumerate(oU): a[k] = r
                    bits = list(s) + [(l[k] >> (wl - 1 - j)) & 1 for k in range(4) for j in range(wl)] + a
                    rows.append(sum(b << p for p, b in enumerate(bits)))
                    ys = [l[k] for k in oL] + [l[k] for k in oU]; outs.append([(y >> (wl - 1 - j)) & 1 for y in ys for j in range(wl)])
    return len(svars) + 4 * wl + 4, rows, [[o[h] for o in outs] for h in range(4 * wl)]
if __name__ == '__main__':
    smin, smax, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for name, sv in (('R0', []), ('R1a', [0])):
        N, rows, T = family(sv)
        for s in range(smin, smax + 1):
            t = time.time(); r = synth(N, rows, T, s, timeout=to); print(f'{name} n=4 w=3 rows={len(rows)} s={s}: {r[0]} ({time.time()-t:.1f}s)', flush=True)
            if r[0] != 'UNSAT': break
