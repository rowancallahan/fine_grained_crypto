import sys,time
from lift4lib import *
def sub3(f,var,val):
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
cache={}
def img(f,var,val):
    k=(f,var,val)
    if k not in cache: cache[k]=n8(sub3(f,var,val))
    return cache[k]
def lostc(fam,var,val):
    imgs=set()
    for f in fam:
        x=img(f,var,val)
        if x not in triv8: imgs.add(x)
    return len(fam)-len(imgs)
