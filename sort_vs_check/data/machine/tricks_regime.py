import json
import tricks as T
R = json.load(open('tricks.json')); g = lambda k: (R.get(k) or {}).get('size')
L = ['| w | n | regime | best A (count/bucket, radix) | which | B: rank-route total (compare+decode+route, raw) | net Batcher | net known×cmpx | best/net(known) |', '|' + '---|' * 9]
for w in T.WS:
    for n in T.NS:
        reg = 'A (2^w ≤ n)' if (1 << w) <= n else 'B (2^w > n)'
        A = {k: g(f'{k}/{n}/{w}') for k in ('bucket', 'radix_lsd', 'radix_msb')}; A = {k: v for k, v in A.items() if v}
        a, an = (min(A.values()), min(A, key=A.get)) if A else (None, 'skipped')
        r = R[f'rank_route/{n}/{w}']; kf = T.BEST_KNOWN[n] * T.cmpx_cost(w)
        best = min(x for x in (a, r['size']) if x)
        L.append(f"| {w} | {n} | {reg} | {a or '–'} | {an} | {r['size']} ({r['raw_compare']}+{r['raw_rank_decode']}+{r['raw_routing']}) | {g(f'net/{n}/{w}')} | {kf} | {best/kf:.2f} |")
s = open('tricks.md').read()
s += """

## Regime table: n items into 2^w buckets

Regime A (2^w ≤ n, many keys per bucket): count per bucket value and write the counts out as sorted output —
bucket (d); radix (c)/(f) are the other A-type options. Regime B (2^w > n, buckets hold ≤ 1 key typically): rank
computation + routing — rank-route (e), parts = pairwise compares + rank thermometer/one-hot decode + selector routing
(raw, pre-simplify; total is simplified). Nothing new was built; this regroups the measured cells.

""" + '\n'.join(L) + """

Reading: in regime A the counting/bucket trick wins outright (w=1: 0.68–1.0× the best-known network; w=2, n ≥ 5:
0.57–0.84×; w=3, n ≥ 9: 0.77–0.91×; w=4 at n=16 it is 1.33× — regime A at w=4 only starts at n=16 and bucket's 2^w factor
already loses). Radix never wins in A. In regime B rank-route is the best trick but loses to the network once w ≥ 4 or so:
1.3–2.8× the best-known network at w ≥ 8 and growing with n (rank-route ≈ 4n²w vs network ≈ 7w·n log²n/4). Routing is
about half of rank-route's cost and compare about 45%, so cheaper rank computation alone cannot close the gap: a ≥ 2n²w
routing term remains.
"""
open('tricks.md', 'w').write(s)
