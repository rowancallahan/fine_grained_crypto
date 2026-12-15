import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m3lib import *
import h3check_impl2 as H
for p in sys.argv[1:]:
    C, ctx = load(p); T = tables(C, ctx); S = members(C, ctx, T)
    N0, k = kills(ctx, S); F = H.Fam(p); N1, k1 = H.kill_table(F)
    print(p, 'N', N0, N1, 'kills', sorted(k.items()) == sorted(k1.items()), k, 'sort', is_sort(C, ctx, T), H.Fam.check_sort(F), 'SL', sl_ok(C, ctx))
