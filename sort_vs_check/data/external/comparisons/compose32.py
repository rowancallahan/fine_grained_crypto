#!/usr/bin/env python3
"""3-key w=2 sorters = 3-comparator networks whose comparators are (2,2) sorter boxes (min -> lower index).
Samples many (network, box-assignment) combos; checks each is a sorter, then pair-comparison coverage."""
import sys, os, json, random, itertools, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from cmpcheck import *
n, w = 3, 2

def compose(net, boxes):
    gates = []; keyw = [[i*w + j for j in range(w)] for i in range(n)]; N = n*w
    for (i, j), b in zip(net, boxes):
        m = {0: keyw[i][0], 1: keyw[i][1], 2: keyw[j][0], 3: keyw[j][1]}
        for g, (a, c, tt) in enumerate(b['gates']):
            gates.append([m[a], m[c], list(tt)]); m[4+g] = N + len(gates) - 1
        o = b['outputs']; keyw[i] = [m[o[0]], m[o[1]]]; keyw[j] = [m[o[2]], m[o[3]]]
    return {'gates': gates, 'outputs': [x for i in range(n) for x in keyw[i]]}

def sorting_nets():
    pairs = [(0,1),(0,2),(1,2)]; res = []
    for net in itertools.product(pairs, repeat=3):
        ok = True
        for x in itertools.product(range(2), repeat=3):  # 0-1 principle on networks
            v = list(x)
            for i, j in net:
                if v[i] > v[j]: v[i], v[j] = v[j], v[i]
            ok &= v == sorted(v)
        if ok: res.append(net)
    return res

if __name__ == '__main__':
    random.seed(1)
    boxes = {int(k): v for k, v in json.load(open(os.path.join(H, 'sorters_2_2.json'))).items()}
    cls = cmp_classes(n, w); nets = sorting_nets(); print('sorting 3-comparator networks:', len(nets), nets)
    rows = []; stat = collections.defaultdict(collections.Counter); ex = {}
    for trial in range(int(sys.argv[1]) if len(sys.argv) > 1 else 600):
        net = random.choice(nets); sizes = random.choice([(9,9,9),(9,9,10),(9,10,10),(10,10,10),(9,9,11),(9,10,11),(10,10,11),(11,11,11)])
        bs = [random.choice(boxes[s]) for s in sizes if boxes.get(s)]
        if len(bs) < 3: continue
        c = compose(net, bs); assert check_sorts(c, n, w)
        size = len(c['gates'])
        # drop unused gates -> size may shrink; keep as is (report composed size)
        cov = coverage(c, n, w, cls); f, p = summarize(cov)
        stat[size][(f, p)] += 1
        if (f, p) != (0, 0) or True: ex.setdefault((size, f, p), (net, c, cov))
    for s in sorted(stat): print('size', s, dict(stat[s]))
    best = {k: v for k, v in ex.items() if k[1] == 0}
    json.dump({str(k): {'net': v[0], 'circuit': v[1], 'cov': {str(p): d for p, d in v[2].items()}} for k, v in ex.items()},
              open(os.path.join(H, 'examples_3_2.json'), 'w'))
