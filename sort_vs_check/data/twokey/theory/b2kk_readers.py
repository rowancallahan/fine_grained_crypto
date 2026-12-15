"""Rigorous quantities of the B2-keykill lemma on actual circuits: readers of key k (live gates with an input literal x_{k,j}),
non-output readers A_k, bound kill' >= |A_k| + w (proved: |Rd_k \\ O_c| >= w via subcube Y containing a c^w key), and the Hall check |A_k|>=w."""
import sys; sys.path.insert(0,'.')
from b2kk_lib import *
for (n,w) in [(4,3),(5,3),(5,4),(8,3),(8,4)]:
    for nm,C in circuits(n,w).items():
        if nm not in ('machine','bucket','net_batcher_ripple','masked1_machine'): continue
        N=n*w; LV=live(C); outs=set(C['outputs'])
        res=[]
        for k in range(n):
            ks=set(range(k*w,(k+1)*w))
            Rd={N+gi for gi in LV if C['gates'][gi][0] in ks or C['gates'][gi][1] in ks}
            Ao=Rd-outs
            res.append((len(Rd),len(Ao)))
        print(n,w,nm,'readers(|Rd|,|Rd\\outs|) per key:',res,'min nonout',min(r[1] for r in res),'bound 2w=',2*w,'4w-1=',4*w-1)
