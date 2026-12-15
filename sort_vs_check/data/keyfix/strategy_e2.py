"""Synergy test: D(k,b,j,b2) vs Kk(k,b)+Z(j,b2) (double-fixing kill vs sum of the two single kills), over all items.
Also: best double kill vs the sequential floor max(max_K + 2(m-1), max_L + 2w)  (proved-step floor)."""
import sys, json
import verify_sl as V
from strategy_e import kill
for p in sys.argv[1:]:
    c = json.load(open(p)); m, w = c['n'], c['w']; R = V.checks(c)
    Z = {(j,b):kill(c,R,{i*w+j:b for i in range(m)}) for j in range(w) for b in (0,1)}
    K = {(k,b):kill(c,R,{k*w+j:b for j in range(w)}) for k in range(m) for b in (0,1)}
    syn=[]; 
    for (k,b),kk in K.items():
        for (j,b2),zz in Z.items():
            fx={k*w+jj:b for jj in range(w)}; fx.update({i*w+j:b2 for i in range(m) if i!=k})
            d=kill(c,R,fx); syn.append((d-kk-zz,d,kk,zz))
    s=min(syn); 
    print(p.split('/')[-1],f"m={m} w={w} N={R['N']} synergy min={s[0]} (D={s[1]},K={s[2]},Z={s[3]}) max={max(syn)[0]} negfrac={sum(x[0]<0 for x in syn)}/{len(syn)}",flush=True)
