"""total top-down peel kill vs structural counts: U = classes with a member gate reading a variable of the peeled layers,
P = classes supported on the peeled layers only (const at the end), N, N_end."""
import sys, itertools
from strat3_lib import *
def support_layers(F, t):
    s = set()
    for v in range(F.V):
        sh = F.V - 1 - v
        if np.any(t != t[F.r ^ (1 << sh)]): s.add(v % F.w)
    return s
fams = fam_circuits()
for nm, c in fams.items():
    if c['n'] * c['w'] > 12: continue
    try: F = Fam(c)
    except AssertionError as e: continue
    n, w = F.n, F.w
    tr = F.triv([]); keys = [norm_row(t) for t in F.G]; cls = {}
    for t, k in enumerate(keys):
        if k not in tr: cls.setdefault(k, []).append(t)
    N = len(cls)
    peeled = set(range(w - 1)); pv = {v for j in peeled for v in F.layer(j)}
    U = set(); P = set(); Pall = {}
    for k, ts in cls.items():
        if any((F.c['gates'][t][1] in pv) or (F.c['gates'][t][2] in pv) for t in ts): U.add(k)
        sup = support_layers(F, F.G[ts[0]])
        if sup <= peeled: P.add(k)
    for cc in (0, 1):
        pr = peel_profile(F, [(j, cc) for j in range(w - 1)])
        tot = sum(p['kill'] for p in pr)
        Nend = N - tot
        print(f'{nm:14s} n={n} w={w} c={cc} N={N} total={tot} N_end={Nend} |U|={len(U)} |P|={len(P)} |UuP|={len(U|P)} tot-|UuP|={tot-len(U|P)} 2n(w-1)={2*n*(w-1)} per-layer {[p["kill"] for p in pr]}')
