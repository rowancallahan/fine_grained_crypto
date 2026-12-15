import pickle, sys
from lift4lib import *
import restr
# a:=0 families (3-var tables over remaining vars (z0,z1,z3) = (b,c,t)), index bits j-> var rem[j]
K,Gs=restr.minfam(restr.restrict(2,0))
print('a0 families',K,len(Gs))
def sub3(f,var,val):
    # restrict 16-bit table f at variable var to val, return 8-bit table over remaining vars
    rem=[i for i in range(4) if i!=var]
    r=0
    for x in range(8):
        z=[0]*4; z[var]=val
        for j,i in enumerate(rem): z[i]=(x>>j)&1
        idx=sum(z[i]<<i for i in range(4))
        if (f>>idx)&1: r|=1<<x
    return r
def n8(f): return f^0xFF if f&1 else f
triv8={n8(x) for x in (0,0xFF,0xAA,0xCC,0xF0,0x55,0x33,0x0F)}
allc=[f for f in range(1,1<<15,2) if False]
classes=[f for f in range(0,1<<16) if not f&1 and f not in triv]
print(len(classes))
def search(F,G,Kmax=7):
    allowedF=set(F)|triv8; allowedG=set(G)|triv8
    A=[f for f in classes if n8(sub3(f,3,0)) in allowedF and n8(sub3(f,2,0)) in allowedG]
    Aset=set(A)
    return A
if __name__=="__main__":
    tot=0
    for i,F in enumerate(Fs):
        for j,G in enumerate(Gs):
            A=search(F,G)
            print(i,j,len(A),flush=True)
