"""Exact B2 cost of the chain gadgets (state as free input), via data/experiments/synth.py.
maj: MAJ(not a, b, t)  (comparison level, LSB-first carry).  pair: (MAJ(not a,b,t1), MAJ(not b,c,t2))."""
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'experiments'))
from synth import synth
maj = lambda x, y, z: int(x + y + z >= 2)
rows1 = [((a, b, t), (maj(1 - a, b, t),)) for a, b, t in itertools.product((0, 1), repeat=3)]
rows2 = [((a, b, c, t1, t2), (maj(1 - a, b, t1), maj(1 - b, c, t2)))
         for a, b, c, t1, t2 in itertools.product((0, 1), repeat=5)]
for name, nin, rows, sizes in (('maj', 3, rows1, range(1, 5)), ('pair', 5, rows2, range(5, 9))):
    for s in sizes:
        r = synth(nin, rows, s)
        print(name, 'size', s, 'SAT' if r not in (None, 'unk') else r, flush=True)
