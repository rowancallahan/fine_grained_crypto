from kills import *
import numpy as np
w=2;n,circs=parse("opt_w2c.txt",w)
names=["a0","a1","b0","b1"]
S=5
def show(c):
    nm=list(names); out=[]
    for k,(a,b,ty) in enumerate(c):
        u,v=nm[a],nm[b]
        s={0:f"{u} & {v}",1:f"{u} & ~{v}",2:f"~{u} & {v}",3:f"~{u} & ~{v}",4:f"{u} ^ {v}"}[ty]
        g=f"g{k+1}"; out.append(f"{g} = {s}"); nm.append(g)
    return "; ".join(out)
for c in circs:
    row=tuple(tuple(S-simulate(n,c,x,cc) for cc in (0,1)) for x in range(n))
    if row[0]==(2,2) and row[2]==(2,2): print(row,show(c))
