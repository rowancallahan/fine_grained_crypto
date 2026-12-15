"""n=2,w=2: the 165 minimal circuits (N=9): kill, |R u C|, exact M_c, kill' at all four (j,c)."""
import sys, collections
from semk_lib import *
sys.path.insert(0, os.path.join(HERE, '..'))
import tk
circs = tk.load_json_circs(os.path.join(HERE, '..', '..', 'experiments', 'circs_2_2_9.json'))
tab = collections.Counter()
for ci in circs:
    c = {'n': 2, 'w': 2, 'gates': [(tuple(o), a, b) for o, a, b in ci['gates']], 'outputs': ci['outputs']} if isinstance(ci, dict) and 'n' not in ci or True else ci
    F = Fam(c); assert F.N == 9
    key = []
    for j in (0, 1):
        for cc in (0, 1):
            I = Img(F, cc, j); M, ok = I.exact(10); assert ok
            key.append((j, cc, I.kill, len(I.RC), M, F.N - M))
    tab[tuple(key)] += 1
for k, v in tab.items(): print(v, 'circuits: (j,c,kill,|RuC|,M_c,kill\')=', k)
