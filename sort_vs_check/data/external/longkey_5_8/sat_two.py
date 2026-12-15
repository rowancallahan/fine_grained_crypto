#!/usr/bin/env python3
"""Item 2 exact NF (SAT, 120 s cap per call) for two free keys + n-2 spread constants; uses best-output-count a plus a few others."""
import sys, itertools, json
sys.path.insert(0, '.')
from lk import *
import numpy as np
from outcount2 import outs2, nclass
n, w = int(sys.argv[1]), int(sys.argv[2]); m = 2 * w
cands = [tuple(a) for a in itertools.combinations(range(0, 1 << w), n - 2)]
cands.sort(key=lambda a: -nclass(a, n, w))
sel = cands[:int(sys.argv[3]) if len(sys.argv) > 3 else 3]
for a in sel:
    tts = [int(''.join(map(str, o[::-1])), 2) for o in outs2(a, n, w)]
    row = {}
    for mode in ('b2', 'nand'):
        T = prep_targets(tts, m, mode)
        row[mode] = (len(T),) + minsize(T, m, mode, hi=60, cap=120)
    print(a, "outputs", nclass(a, n, w), row, flush=True)
