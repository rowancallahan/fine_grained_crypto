#!/usr/bin/env python3
"""2-key w=2 sorters (the single pair): does any wire compute [a<=b]/[a<b] (full) or the top-bit comparison (prefix)?"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from cmpcheck import *
n, w = 2, 2; cls = cmp_classes(n, w)
for s, L in sorted(json.load(open(os.path.join(H, 'sorters_2_2.json'))).items(), key=lambda kv: int(kv[0])):
    st = collections.Counter(); sets = set()
    for c in L:
        assert check_sorts(c, n, w)
        W, M = wire_tts(c, n, w); sets.add(tuple(sorted(min(v, M ^ v) for v in W[4:])))
        st[summarize(coverage(c, n, w, cls))] += 1
    print('size', s, 'circuits', len(L), 'distinct gate-fn sets', len(sets), '(full,prefix) counts', dict(st))
