import itertools, numpy as np
from kills import simulate, opf
from sch import LE
def build(w,style):
    # wires: inputs 0..2w-1: a_0..a_{w-1}, b_0..b_{w-1}; gates list (a,b,ty) types on normalized wires; we evaluate with own semantics instead
    n=2*w; g=[]; # use explicit python lambdas, but simulate() needs ty in 0..4 over normalized wires -> build via truth-table normalization
    return None
# Instead build circuits as truth-table wires and derive types by normalization
def tt_inputs(w):
    n=2*w;NT=1<<n
    return [sum(1<<x for x in range(NT) if (x>>i)&1) for i in range(n)],NT
def chain(w,style):
    var,NT=tt_inputs(w);FULL=(1<<NT)-1;n=2*w
    wires=list(var); desc=[]  # desc: (u,v,ty) in normalized terms
    nm=[]  # normalized function table per wire index, plus flip flag relative to semantic
    sem=list(var)   # semantic functions
    flips=[0]*n
    def gate(u,v,op):  # op: function on semantic bit values (x,y)->bit
        # semantic result
        r=0
        for x in range(NT):
            if op((sem[u]>>x)&1,(sem[v]>>x)&1): r|=1<<x
        # normalized wires: n_u = sem_u ^ flip_u ; find ty such that normalized result = ty(n_u,n_v) up to output flip
        for ty in range(5):
            for of in (0,1):
                ok=True
                for x in range(NT):
                    nu=((sem[u]>>x)&1)^flips[u]; nv=((sem[v]>>x)&1)^flips[v]
                    out=opf(ty,nu,nv)^of
                    if out!=((r>>x)&1)^ (r&1) ^ 0 and False: pass
                # compare with normalized result
                nr=(r if not (r&1) else (~r)&FULL); fl=r&1
                ok=all(( opf(ty,((sem[u]>>x)&1)^flips[u],((sem[v]>>x)&1)^flips[v]) ) ==((nr>>x)&1) for x in range(NT))
                if ok:
                    sem.append(r);flips.append(fl);desc.append((u,v,ty));return len(sem)-1
        raise Exception("no type")
    XOR=lambda x,y:x^y
    AND=lambda x,y:x&y
    if style=='pivot':
        c=gate(w-1,2*w-1,lambda x,y:x&(1-y))   # a>b at lsb
        for k in range(w-2,-1,-1):
            a=k;b=w+k
            d=gate(a,b,XOR); e=gate(c,b,XOR); f=gate(d,e,lambda x,y:(1-x)&y); c=gate(f,a,XOR)
    elif style=='ripple':
        c=gate(w-1,2*w-1,lambda x,y:x&(1-y))
        for k in range(w-2,-1,-1):
            a=k;b=w+k
            u=gate(c,a,XOR); v=gate(c,b,XOR); f=gate(u,v,lambda x,y:x&(1-y)); c=gate(c,f,XOR)
    return n,desc,sem[-1]
for style in ('ripple','pivot'):
    for w in (2,3,4):
        n,desc,out=chain(w,style)
        var,NT=tt_inputs(w)
        # output equals ¬LE or LE up to flip
        f=LE(w)
        tgt=0
        for x in range(NT):
            a=b=0
            for i in range(w): a=a*2+((x>>i)&1); b=b*2+((x>>(w+i))&1)
            if a>b: tgt|=1<<x     # out computes a>b = ¬LE
        okf=(out==tgt or out==(~tgt)&((1<<NT)-1))
        S=len(desc)
        # kill table
        names=[f"a{i}" for i in range(w)]+[f"b{i}" for i in range(w)]
        base=simulate(n,desc,None,0)
        tab={names[x]:tuple(S-simulate(n,desc,x,c) for c in (0,1)) for x in range(n)}
        print(style,w,"correct",okf,"size",S,"=4w-3?",S==4*w-3,"base",base);print("  kills",tab)
