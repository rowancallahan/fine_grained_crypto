import json
from circ import Circ, verify
import programs as P, tricks as T, sidebases as SB
def parts(n, w):
    V = 1 << w
    c = Circ(n * w)
    G = [T.ge_indicators(c, [i * w + j for j in range(w)]) for i in range(n)]
    dec = c.size
    s = {}
    for v in range(1, V):
        Th = P.thermo_best(c, [G[i][v - 1] for i in range(n)])
        s[v] = [Th[n - 1 - p] for p in range(n)]
    cnt = c.size - dec
    outs = []
    for p in range(n):
        for j in range(w):
            t = w - 1 - j; acc = None
            for m in range(1, V >> t):
                x = s[m << t][p]; acc = x if acc is None else c.XOR(acc, x)
            outs.append(acc)
    c.outputs = outs
    emit = c.size - dec - cnt
    verify(c, 'sort', n, w)
    nand = SB.to_nand(c).size
    return dict(n=n, w=w, decode=dec, count=cnt, emit=emit, total=c.size, nand=nand)
res = []
for w in range(1, 7):
    for n in (32, 64, 128):
        if w == 1:
            c = P.sorter_1bit_best(n); verify(c, 'sort', n, 1)
            r = dict(n=n, w=1, decode=0, count=c.size, emit=0, total=c.size, nand=SB.to_nand(c).size)
        else:
            r = parts(n, w)
        res.append(r); print(json.dumps(r), flush=True)
json.dump(res, open('bucket_cost.json', 'w'), indent=0)
