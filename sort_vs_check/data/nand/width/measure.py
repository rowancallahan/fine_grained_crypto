import sys,glob,itertools
from nw import *
def load(f):
    L=open(f).read().split('\n'); n,w,g,no=map(int,L[0].split()); outs=list(map(int,L[1].split()))
    gates=[tuple(map(int,L[2+i].split())) for i in range(g)]
    return n,w,gates,outs
def fam(N,gates,ins_override,full):
    ins,_=tts(N); ins=list(ins)
    for p,c in ins_override.items(): ins[p]=full if c else 0
    val=list(ins)
    for a,b in gates: val.append(full^(val[a]&val[b]))
    return val[N:],ins
def counts(N,gates,ov):
    ins0,full=tts(N)
    v,ins=fam(N,gates,ov,full)
    atoms={0,full}|set(ins)   # projections of free vars (ins of fixed vars are const)
    fs={x for x in v if x not in atoms}
    M=len(fs)
    cls=set()
    lit=atoms|{full^a for a in atoms}
    for x in v:
        if x in lit: continue
        cls.add(min(x,full^x))
    return M,len(cls)
def measure(f):
    n,w,gates,outs=load(f); N=n*w
    ok=verify(n,w,gates,outs)
    M0,N0=counts(N,gates,{})
    res={}
    def col(j,pat): return {i*w+j:pat[i] for i in range(n)}
    best={}
    for name,j,pats in [('MSB',0,[(0,)*n,(1,)*n]),('LSB',w-1,list(itertools.product((0,1),repeat=n)))]:
        km=0;kn=0;arg=None
        for pat in pats:
            M1,N1=counts(N,gates,col(j,pat))
            if M0-M1>km: km=M0-M1;arg=pat
            kn=max(kn,N0-N1)
        best[name]=(km,kn,arg)
    # MSB all-0 and all-1 separately
    sep=[]
    for c in (0,1):
        M1,N1=counts(N,gates,col(0,(c,)*n)); sep.append((M0-M1,N0-N1))
    return n,w,len(gates),ok,M0,N0,best,sep
if __name__=='__main__':
    for f in sys.argv[1:]:
        n,w,g,ok,M0,N0,best,sep=measure(f)
        print(f.split('/')[-1],'n=%d w=%d gates=%d ok=%s M=%d N=%d'%(n,w,g,ok,M0,N0),'MSB(func,class,pat)=%s LSB=%s MSBsep0/1=%s'%(best['MSB'],best['LSB'],sep),'5(n-1)+1=%d'%(5*(n-1)+1),flush=True)
