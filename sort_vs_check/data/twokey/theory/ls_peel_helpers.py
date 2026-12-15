import random
def mask_every_layer(c, w, rng):
    V = 2 * w; pre = []; sub = {}; n = V
    for j in range(w - 1):
        cand = [v for v in range(V) if v % w > j]
        h1 = rng.choice(cand); h2 = rng.choice(cand)
        pre += [((0, 1, 1, 0), j, h1), ((0, 1, 1, 0), w + j, h2), ((0, 1, 1, 0), n, h1), ((0, 1, 1, 0), n + 1, h2)]
        sub[j] = n + 2; sub[w + j] = n + 3; n += 4
    off = len(pre)
    f = lambda a: sub.get(a, a) if a < V else a + off
    return {'n': 2, 'w': w, 'gates': pre + [(op, f(a), f(b)) for op, a, b in c['gates']], 'outputs': None}
