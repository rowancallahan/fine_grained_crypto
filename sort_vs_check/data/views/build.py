import random, itertools
from lib import *
class B:
    def __init__(s,n,cse=True):
        s.n=n; s.g=[]; s.cse=cse; s.memo={}
    def gate(s,a,b,tt):
        # a,b ints or 0/1 consts as ('c',v)
        ca=isinstance(a,tuple); cb=isinstance(b,tuple)
        if ca and cb:
            return ('c',tt[2*a[1]+b[1]])
        if ca:
            # function of b only
            f=(tt[2*a[1]],tt[2*a[1]+1]); return s.unary(b,f)
        if cb:
            f=(tt[b[1]],tt[2+b[1]]); return s.unary(a,f)
        if a==b:
            f=(tt[0],tt[3]); return s.unary(a,f)
        key=(a,b,tuple(tt))
        if s.cse and key in s.memo: return s.memo[key]
        s.g.append([a,b,list(tt)]); r=2*s.n+len(s.g)-1
        s.memo[key]=r; return r
    def unary(s,x,f):
        if f==(0,0): return ('c',0)
        if f==(1,1): return ('c',1)
        if f==(0,1): return x
        raise Exception('negation needed')
    AND=lambda s,a,b:s.gate(a,b,[0,0,0,1])
    OR=lambda s,a,b:s.gate(a,b,[0,1,1,1])
    XOR=lambda s,a,b:s.gate(a,b,[0,1,1,0])
    ANDN=lambda s,a,b:s.gate(a,b,[0,0,1,0])   # a&~b
    NANDN=lambda s,a,b:s.gate(a,b,[0,1,0,0])  # ~a&b
    XNOR=lambda s,a,b:s.gate(a,b,[1,0,0,1])
    def circ(s,outs,kind='sort'):
        for o in outs: assert not isinstance(o,tuple),'const out'
        return dict(kind=kind,n=s.n,w=2,size=len(s.g),gates=s.g,outputs=list(outs))
def cmp_ripple(b,x,y):
    (ha,la),(hb,lb)=x,y
    dh=b.XOR(ha,hb); dl=b.XOR(la,lb)
    ga=b.ANDN(ha,hb); gl=b.ANDN(la,lb)
    t=b.ANDN(gl,dh); gt=b.OR(ga,t)
    th=b.AND(gt,dh); tl=b.AND(gt,dl)
    return (b.XOR(ha,th),b.XOR(la,tl)),(b.XOR(hb,th),b.XOR(lb,tl))
def cmp_ripple_b(b,x,y):
    (ha,la),(hb,lb)=x,y
    dh=b.XOR(ha,hb); dl=b.XOR(la,lb)
    s0=b.ANDN(la,lb); e=b.XOR(ha,s0); gt=b.XOR(s0,b.AND(dh,e))
    th=b.AND(gt,dh); tl=b.AND(gt,dl)
    return (b.XOR(ha,th),b.XOR(la,tl)),(b.XOR(hb,th),b.XOR(lb,tl))
def cmp_direct(b,x,y):
    (ha,la),(hb,lb)=x,y
    dh=b.XOR(ha,hb); dl=b.XOR(la,lb)
    minh=b.AND(ha,hb); maxh=b.OR(ha,hb)
    t=b.AND(ha,dl); p=b.XOR(la,t); pp=b.XOR(dl,p)
    q=b.AND(la,lb); r=b.OR(la,lb)
    minl=b.XOR(q,b.AND(dh,b.XOR(q,p)))
    maxl=b.XOR(r,b.AND(dh,b.XOR(r,pp)))
    return (minh,minl),(maxh,maxl)
def cmp_mux(b,x,y):
    # lt via sum of products then mux selects
    (ha,la),(hb,lb)=x,y
    dh=b.XOR(ha,hb)
    ga=b.ANDN(ha,hb); gl=b.ANDN(la,lb)
    gt=b.OR(ga,b.ANDN(gl,dh))   # a>b
    # min_x = gt? b_x : a_x = a_x ^ (gt&(a_x^b_x))
    dl=b.XOR(la,lb)
    mnh=b.XOR(ha,b.AND(gt,dh)); mnl=b.XOR(la,b.AND(gt,dl))
    mxh=b.XOR(hb,b.AND(gt,dh)); mxl=b.XOR(lb,b.AND(gt,dl))
    return (mnh,mnl),(mxh,mxl)
CMPS=dict(ripple=cmp_ripple,rippleb=cmp_ripple_b,direct=cmp_direct)
def batcher(n):
    # odd-even merge sort comparators for arbitrary n via pruned power of 2
    m=1
    while m<n: m*=2
    out=[]
    def merge(lo,hi,r):
        step=r*2
        if step<hi-lo:
            merge(lo,hi,step); merge(lo+r,hi,step)
            for i in range(lo+r,hi-r,step): out.append((i,i+r))
        else: out.append((lo,lo+r))
    def sort(lo,hi):
        if hi-lo>=1:
            mid=lo+(hi-lo)//2; sort(lo,mid); sort(mid+1,hi); merge(lo,hi,1)
    sort(0,m-1)
    return [(i,j) for i,j in out if j<n]
def insertion(n): return [(j,j+1) for i in range(1,n) for j in range(i-1,-1,-1)]
def bubble(n): return [(j,j+1) for i in range(n-1) for j in range(n-1-i)]
OPT={3:[(0,1),(1,2),(0,1)],4:[(0,1),(2,3),(0,2),(1,3),(1,2)],
 5:[(0,1),(3,4),(2,4),(2,3),(0,3),(0,2),(1,4),(1,3),(1,2)],
 6:[(0,5),(1,3),(2,4),(1,2),(3,4),(0,3),(2,5),(0,1),(2,3),(4,5),(1,2),(3,4)]}
def nets(n):
    d={'batcher':batcher(n),'insertion':insertion(n),'bubble':bubble(n)}
    if n in OPT: d['opt']=OPT[n]
    return d
def keynet(n,net,cmpname,cse=True):
    b=B(n,cse); keys=[(2*i,2*i+1) for i in range(n)]
    for k,(i,j) in enumerate(net):
        f=CMPS[cmpname[k%len(cmpname)]] if isinstance(cmpname,list) else CMPS[cmpname]
        keys[i],keys[j]=f(b,keys[i],keys[j])
    outs=[x for k in keys for x in k]
    return b.circ(outs)
def sort1(b,xs,net,mode):
    """1-bit sorter, returns list T where T[k]=1 iff count>=n-k (ascending sorted bits)."""
    n=len(xs)
    if mode=='net':
        v=list(xs)
        for i,j in net:
            lo=b.AND(v[i],v[j]); hi=b.OR(v[i],v[j]); v[i],v[j]=lo,hi
        return v
    # adder mode: popcount then thresholds
    cols=[list(xs)]  # weight-columns
    bits=[]
    w=0
    while w<len(cols):
        col=cols[w]
        while len(col)>1:
            if len(col)>=3:
                a,c,d=col.pop(),col.pop(),col.pop()
                t=b.XOR(a,c); s=b.XOR(t,d); cy=b.OR(b.AND(a,c),b.AND(t,d))
                # carry = maj
                col.append(s)
                if w+1>=len(cols): cols.append([])
                cols[w+1].append(cy)
            else:
                a,c=col.pop(),col.pop()
                s=b.XOR(a,c); cy=b.AND(a,c); col.append(s)
                if w+1>=len(cols): cols.append([])
                cols[w+1].append(cy)
        bits.append(col[0] if col else ('c',0)); w+=1
    T=[]
    for k in range(n):
        j=n-k; res=('c',1)
        for i,ci in enumerate(bits):
            if (j>>i)&1: res=ci if res==('c',1) else b.AND(ci,res)
            else: res=('c',1) if res==('c',1) else b.OR(ci,res)
        # handle higher bits of j beyond len(bits): none since j<=n
        T.append(res)
    return T
def histogram(n,modes,nets3,lform=0,cse=True):
    b=B(n,cse)
    H=[2*i for i in range(n)]; L=[2*i+1 for i in range(n)]
    f1=[b.OR(H[i],L[i]) for i in range(n)]
    f3=[b.AND(H[i],L[i]) for i in range(n)]
    T1=sort1(b,f1,nets3[0],modes[0]); T2=sort1(b,H,nets3[1],modes[1]); T3=sort1(b,f3,nets3[2],modes[2])
    outs=[]
    for k in range(n):
        h=T2[k]
        if lform==0: l=b.XOR(b.XOR(T1[k],T2[k]),T3[k])
        else: l=b.OR(b.ANDN(T1[k],T2[k]),T3[k])
        outs+= [h,l]
    return b.circ(outs)
