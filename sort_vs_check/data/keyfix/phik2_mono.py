"""numeric monotonicity check: adding random wires to a family never lowers any rl_no(k,c)."""
import random
from phik2 import *
rng = random.Random(5); bad = 0; tot = 0
for fn in ['phik2_out/c32_1.json', 'adv_sem_3_2_best.json', 'adv_phi_out/4_2_saB_s1.json', '../twokey/newupper/circ_3_3_N50_s4.json']:
    c = load(fn); ev = Ev2(c['n'], c['w']); base = ev.rls(c['gates'], live=False)[0]
    for _ in range(200):
        g = list(c['gates']); W = ev.V + len(g)
        for _ in range(rng.randint(1, 6)):
            op = tuple(rng.randint(0, 1) for _ in range(4)); g.append((op, rng.randrange(ev.V + len(g)), rng.randrange(ev.V + len(g))))
        r = ev.rls(g, live=False)[0]; tot += 1
        if any(x < y for x, y in zip(r, base)): bad += 1
print('supersets tested', tot, 'violations', bad)
