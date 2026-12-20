"""two-key sorter families: top-tie kill, bottom-tie kill, sequential top losses. inputs var = level*2+key (level 0 top)."""
import sys, pickle; sys.path.insert(0,'../crazy')
import lib
from an import residual_family, norm
def fam_of(gates,n): 
    tts=lib.evalc(n,gates)[n:]; iv=set(lib.invars(n)); 
    return frozenset(c for c in (norm(t,n) for t in tts) if c and c not in iv)
def kills(f,w):
    n=2*w
    top=[len(f)-len(residual_family(f,n,{0:c,1:c})[0]) for c in (0,1)]
    bot=[len(f)-len(residual_family(f,n,{2*(w-1):c,2*(w-1)+1:c})[0]) for c in (0,1)]
    # sequential: a0:=0 then b0:=0 (and the other order, and constants 1)
    seq=[]
    for x,y in ((0,1),(1,0)):
        for c in (0,1):
            f1,_=residual_family(f,n,{x:c}); f2,_=residual_family(f,n,{x:c,y:c})
            seq.append((len(f)-len(f1),len(f1)-len(f2)))
    return top,bot,seq
