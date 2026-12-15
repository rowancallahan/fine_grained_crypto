#!/usr/bin/env python3
"""sat_clamp on spreads with all a_i >= 1 (a_i=0 gives a trivially constant word); usage: sat_clamp_sub.py n w part nparts"""
import sys, itertools
sys.path.insert(0, '.')
from lk import *
n, w, part, parts = map(int, sys.argv[1:5])
for idx, a in enumerate(itertools.combinations(range(1, 1 << w), n - 1)):
    if idx % parts != part: continue
    tts = clamp_tts(a, n, w); row = {}
    for mode in ('b2', 'nand'):
        T = prep_targets(tts, w, mode); row[mode] = (len(T),) + minsize(T, w, mode, hi=60, cap=120)
    print(a, row, flush=True)
