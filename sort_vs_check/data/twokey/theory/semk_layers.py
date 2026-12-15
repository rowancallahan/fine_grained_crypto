"""all layers j and constants c: kill, |R_j u C_j(c)|, exact M_c (or cone), kill'.  usage: semk_layers.py name"""
import sys, json
from semk_all import *
K = K8 + '/cell33/'
SRC = {'net_3_2': lambda: kf.network_sorter(3, 2), 'net_3_3': lambda: kf.network_sorter(3, 3), 'net_4_2': lambda: kf.network_sorter(4, 2),
       'net_4_3': lambda: kf.network_sorter(4, 3), 'net_2_3': lambda: kf.network_sorter(2, 3),
       'mach_3_2': lambda: load(K + 'machine_sort_3_2.json'), 'mach_3_3': lambda: load(K + 'machine_sort_3_3.json'),
       'plain_2_3': lambda: load(os.path.join(base, 'doubling/plain_2_3.json')),
       'bz_3_3_1': lambda: load_bz(os.path.join(base, 'layermenu/bzfam/sorter_3_3_1.json')),
       'bz_4_3_1': lambda: load_bz(os.path.join(base, 'blockzero/sorter_4_3_1.json'))}
nm = sys.argv[1]; c = SRC[nm](); F = Fam(c); best = SMALL.get((F.n, F.w), [None, None])
print(f'{nm}: n={F.n} w={F.w} N={F.N} best_known_sorter(lo,up)={best}', flush=True)
for j in range(F.w):
    for cc in (0, 1):
        I = Img(F, cc, j); cone, _ = I.cone(3 if F.N > 200 else 20); M = I.exact(40)
        Ms = M[0] if M[1] else None
        print(f'  j={j} c={cc} kill={I.kill} RC={len(I.RC)} tight={I.kill == len(I.RC)} cone={cone} M_exact={Ms} kill\'>={F.N - cone} kill\'={None if Ms is None else F.N - Ms}', flush=True)
