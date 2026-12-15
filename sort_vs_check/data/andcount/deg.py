"""ANF degree of checker and sorter outputs (and max over sorter outputs)."""
import sys
from mc import targets
def anf(tt, N):
    a = list(tt)
    for i in range(N):
        for x in range(1<<N):
            if x>>i & 1: a[x] ^= a[x^(1<<i)]
    return max([bin(x).count('1') for x in range(1<<N) if a[x]] or [0])
for n,w in [(2,1),(3,1),(4,1),(5,1),(2,2),(3,2),(2,3),(3,3),(2,4),(4,2),(2,5),(2,6)]:
    N=n*w
    if N>14: continue
    c=targets('check',n,w); s=targets('sort',n,w)
    dc=anf([r[0] for r in c],N); ds=[anf([r[t] for r in s],N) for t in range(N)]
    print(n,w,'deg check',dc,'sorter max',max(ds),'per-output',ds,flush=True)
