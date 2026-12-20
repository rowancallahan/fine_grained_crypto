import json, sys
for f in sys.argv[1:]:
    d = json.load(open(f)); W = d['w']; NI = 2 * W
    ok = True
    for x in range(1 << NI):
        vals = [(x >> i) & 1 for i in range(NI)]
        for u, v, o in d['gates']: vals.append(o[2 * vals[u] + vals[v]])
        a = sum(((x >> j) & 1) << (W - 1 - j) for j in range(W)); b = sum(((x >> (W + j)) & 1) << (W - 1 - j) for j in range(W))
        want = [(min(a, b) >> (W - 1 - j)) & 1 for j in range(W)] + [(max(a, b) >> (W - 1 - j)) & 1 for j in range(W)]
        got = [vals[o] for o in d['outputs']]
        if got != want: ok = False; break
    print(f, 'sorter' if ok else f'WRONG at x={x}')
