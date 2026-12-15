"""S3-level test for IsolatedMask: vars t',i1,a1,b1 (keys i=(0,i1), a=(0,a1), b=(t',b1); tops of i,a fixed 0).
Can the sorter outputs be computed by a straight-line family in which the ONLY t'-dependent 'pure readers'
(functions op(t',H) with H t'-free) are the class of g' = t' xor P?  BFS over functions (16-point tables):
allowed members: t'-free functions (any), +-g', and 'deep' t'-dependent functions (pair (f|t'=1, f|t'=0) takes >= 3 values).
Closure under binary ops starting from atoms + g' ; report which outputs are reachable without creating a pure reader."""
import itertools, sys
N=4; R=16
def var(i): return sum(1<<r for r in range(R) if (r>>i)&1)
T,I,A,B=var(0),var(1),var(2),var(3); FULL=(1<<R)-1
def cof(f,v):  # restrict t' (bit0) to v: function on 8 points indexed by r>>1
    return tuple((f>>r)&1 for r in range(R) if (r&1)==v)
def deps(f): return cof(f,0)!=cof(f,1)
def pure(f):
    a,b=cof(f,1),cof(f,0)
    return deps(f) and len(set(zip(a,b)))<=2
Pdef=int(sys.argv[1]) if len(sys.argv)>1 else 0
P=[I&A, I|A, B, I, I^A][Pdef]
G=T^P
def nm(f): return f if not (f&1) else FULL^f
allowed=lambda f: (not deps(f)) or nm(f)==nm(G) or not pure(f)
start={0,FULL,T,I,A,B,FULL^T,FULL^I,FULL^A,FULL^B,G,FULL^G}
# t'-free closure is huge; restrict t'-free functions to those generated (all 2^8 funcs of i1,a1,b1 allowed for free)
free=set()
for k in range(256):
    f=0
    for r in range(R):
        if (k>>(r>>1))&1: f|=1<<r
    free.add(f)
S=set(start)|free
ops=[lambda x,y:x&y, lambda x,y:x|y, lambda x,y:x^y, lambda x,y:x&(FULL^y), lambda x,y:(FULL^x)&y, lambda x,y:FULL^(x&y), lambda x,y:FULL^(x|y), lambda x,y:FULL^(x^y)]
dep=[f for f in S if deps(f)]
changed=True
while changed:
    changed=False
    dl=list(S)
    newf=set()
    depl=[f for f in dl if deps(f)]
    for x in depl:
        for y in dl:
            for op in ops:
                z=op(x,y)
                if z not in S and allowed(z): newf.add(z)
    if newf: S|=newf; changed=True
    if len(S)>20000: break
maj=lambda x,y,z:(x&y)|(x&z)|(y&z)
mn=(I&A)&(T|B); md=(T&(I|A))|((FULL^T)&maj(I,A,B)); mx=(T&B)|((FULL^T)&(I|A|B))
print('P choice',Pdef,'|S|',len(S),'min_low',mn in S,'mid_low',md in S,'max_low',mx in S)
