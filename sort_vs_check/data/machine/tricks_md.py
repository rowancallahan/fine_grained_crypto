import json, math
import tricks as T
R = json.load(open('tricks.json')); X = json.load(open('tricks_ext.json'))
g = lambda k: (R.get(k) or {}).get('size')
cols = ['count1', 'radix_lsd', 'radix_msb', 'bucket', 'rank_route']
L = ['| w | n | LB (4w-1)⌈log₂n!⌉ | checker | net (Batcher, meas.) | net (best-known count × cmpx) | counting (b) | LSD radix (c) | MSB radix (f) | bucket (d) | rank-route (e) | best trick ÷ checker | best trick ÷ net(known) |', '|' + '---|' * 13]
beats_lb = {}; wlog = []
for w in T.WS:
    for n in T.NS:
        net = g(f'net/{n}/{w}'); kf = T.BEST_KNOWN[n] * T.cmpx_cost(w); ck = T.checker_cost(n, w); lb = T.lb_cost(n, w)
        v = {c: g(f'{c}/{n}/{w}') for c in cols}
        # count1 at w=1 is the same circuit as bucket
        ok = {c: x for c, x in v.items() if x}
        bn, bv = min(ok.items(), key=lambda t: t[1]) if ok else (None, None)
        allbest = min([bv] if bv else [] + [net])
        best = min(x for x in [bv, net, kf] if x)
        bold = lambda c: ('**%d**' % v[c] if v[c] == bv and v[c] < min(net, kf) else str(v[c])) if v[c] else '–'
        L.append(f"| {w} | {n} | {lb} | {ck} | {net} | {kf} | {bold('count1')} | {bold('radix_lsd')} | {bold('radix_msb')} | {bold('bucket')} | {bold('rank_route')} | {round(best/ck,2)} ({'net' if best in (net,kf) else bn}) | {round(bv/kf,2) if bv else '–'} |")
        if bv and bv < lb: beats_lb.setdefault(w, []).append(n)
        if w >= math.ceil(math.log2(n)): wlog.append((w, n, best / ck, bn if bv == best else 'net'))
tab = '\n'.join(L)
w1 = [n for n in T.NS if g(f'count1/{n}/1') < 2 * math.ceil(math.log2(math.factorial(n)))]
ratios = {(w, n): r for w, n, r, _ in wlog}
sl = lambda c, a: R[f'{c}/16/{a}']
ext = '\n'.join(f"| {k.split('/')[1]} | {k.split('/')[0]} | {v['bucket']} | {v['batcher']} | {v['lb']} | {v['checker']} | {v['bucket']/v['lb']:.2f} | {v['bucket']/v['checker']:.1f} |" for k, v in X.items())
splits = '\n'.join(f"| {c} | {w} | {R[f'{c}/16/{w}']['size']} | " + ' / '.join(f'{k[4:]} {v}' for k, v in R[f'{c}/16/{w}'].items() if k.startswith('raw_')) + ' |' for c in ('radix_lsd', 'radix_msb', 'rank_route') for w in (4, 8, 16))
open('tricks_table.md', 'w').write(f"""{tab}

BEATS_LB={beats_lb}
W1_below_2ceil={w1}
""")
open('/tmp/claude-0/s/511627498452/scratchpad/ext.txt', 'w').write(ext + '\n\n' + splits)
print(beats_lb, w1); print(sorted(wlog, key=lambda t: t[2])[:3], sorted(wlog, key=lambda t: -t[2])[:3])
