"""Technique map, transfer (b): residual-function count under restrictions of a general circuit.
For A = k fixed keys (w bits each) the residual outputs are determined by the multiset of fixed keys:
R_k = C(2^w+k-1, k).  All residual circuits of one circuit C differ only in the constants fed on the
edges leaving A, so log2 R_k <= e_A (edges out of A-variables / A-only gates into mixed gates);
every mixed gate has <= 2 in-edges, so  #mixed gates >= log2(R_k)/2.  Compare with the proved 2nw+n-3
and the comparator-network bound ceil(log2 n!)*(4w-1)."""
from math import comb, log2, factorial, ceil
print("n  w | best cut bound  max_k log2(R_k)/2 | proved 2nw+n-3 | comparator-net bound")
for n,w in [(4,3),(8,4),(16,8),(64,8),(256,16),(2**10,10)]:
    best=max(log2(comb(2**w+k-1,k))/2 for k in range(1,n))
    print(n,w,"|",round(best,1),"|",2*n*w+n-3,"|",ceil(log2(factorial(n)))*(4*w-1))
