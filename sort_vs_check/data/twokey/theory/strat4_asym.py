"""strat4: is N0=N1 / I0=I1 structural?  random redundant extras + masks on natural sorters (w=3,4)."""
import sys, os, random, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..'))
import tk, strat4_count as S4, ls_peel_helpers as HH
cnt = collections.Counter(); worst = None
for w in (3, 4):
    for v in (0, 1):
        for ex in (0, 2, 5, 10, 20):
            for sd in range(6):
                rng = random.Random(sd * 100 + ex)
                c = tk.ripple(w, v, rng, extra=ex)
                if sd % 2: c = HH.mask_every_layer(c, w, rng)
                o = S4.analyse(c)
                sym = (o['N0'] == o['N1'], o['ov'] == o['U'] == o['N0'])
                cnt[(w, sym)] += 1
                d = o['k0'] + o['k1'] - 2 * o['pair_dups']
                if worst is None or d < worst[0]: worst = (d, w, v, ex, sd, o['k0'], o['k1'], o['pair_dups'])
print(sorted(cnt.items())); print('min (k0+k1-2*pairdups), params, k0,k1,pairdups:', worst)
