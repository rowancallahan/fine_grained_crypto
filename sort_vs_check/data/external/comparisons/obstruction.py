"""Task 4: explicit 2-key B2 sorter with 7w-4 gates (compare chain + masked swap) and the observation that NO gate computes a comparison
function (the chain state s_0 equals [a>b] only on a != b).  Also: exact-comparison circuit (for contrast) has such a gate."""
from cmplib import *
XOR=(0,1,1,0); AND=(0,0,0,1); OR=(0,1,1,1)
def two_key(w):
    n=2; g=[]; 
    def add(a,b,op): g.append((a,b,op)); return n*w+len(g)-1
    A=lambda j:j; B=lambda j:w+j
    d=[add(A(j),B(j),XOR) for j in range(w)]
    s=A(w-1)                       # chain state initialised with the raw wire a_LSB
    for j in range(w-2,-1,-1):
        t=add(A(j),s,XOR); u=add(d[j],t,AND); s=add(s,u,XOR)   # s := d_j ? a_j : s
    outs_min=[None]*w; outs_max=[None]*w
    outs_min[0]=add(A(0),B(0),AND); outs_max[0]=add(A(0),B(0),OR)
    for j in range(1,w):
        p=add(s,d[j],AND); outs_min[j]=add(A(j),p,XOR); outs_max[j]=add(B(j),p,XOR)
    return g, outs_min+outs_max
if __name__=='__main__':
    for w in (2,3,4):
        g,o=two_key(w); ok=verify_sorter(2,w,g,o); h=detect(2,w,g,o)
        tt,M=wires(2,w,g)
        # DC comparison: s equals [a>b] on a!=b
        print(f'w={w}: gates {len(g)} (7w-4={7*w-4}) sorts={ok} exact-comparison wires: {h}')
