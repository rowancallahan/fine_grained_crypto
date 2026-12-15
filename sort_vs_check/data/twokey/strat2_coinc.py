r"""Coincidence statistics for strategy 2: per family, #(thr gate, side) incidences of Lemma-O killed inputs, how many distinct, how many land in X / R / new, max multiplicity of a new input.
usage: python3 strat2_coinc.py files"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strat2_lemmaO import *
for f in sys.argv[1:]:
    c = load(f)
    if c is None or c['V'] > 17: continue
    F = Fam(c)
    if len(F.thr) < F.n: continue
    RX = F.Rc | F.Xc; inc = collections.Counter(); tot = 0; land = collections.Counter()
    for k in F.thr:
        res, info = lemmaO(F, k)
        for cc in (0, 1):
            for m in res[cc]:
                tot += 1; land['X' if m in F.Xc else 'R' if m in F.Rc else 'new'] += 1
                if m not in RX: inc[(cc, m)] += 1
    mult = max(inc.values()) if inc else 0
    print(f"{c['name'][:26]:26s} n={F.n:2d} incidences={tot:3d} land={dict(land)} distinct_new(side,class)={len(inc)} max_mult={mult}")
