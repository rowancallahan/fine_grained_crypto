"""Definitions of H4_s3xor.py without the search loop (imported by H4_build.py --xor)."""
"""H4: S3-level local search (vars y=t', i, a, b; 16 rows) for a Spec family containing the x:=0 sorter low outputs
in which the ONLY collapsing class under y:=0 is an XOR reader g' = y xor P (P a wire: atom or member).
Such a Spec plugs into H4_build.py's construction to give an XOR-type isolated instance."""
import random, sys, itertools
R=16; FULL=(1<<R)-1
def var(i): return sum(1<<r for r in range(R) if (r>>i)&1)
T,I,A,B=var(0),var(1),var(2),var(3); IN=[T,I,A,B]
maj=lambda x,y,z:(x&y)|(x&z)|(y&z)
TG=[(I&A)&(T|B),(T&(I|A))|((FULL^T)&maj(I,A,B)),(T&B)|((FULL^T)&(I|A|B))]
OPS=list(itertools.product((0,1),repeat=4))
def ap(o,x,y):
    r=0
    for k,(p,q) in enumerate(((0,0),(0,1),(1,0),(1,1))):
        if o[k]: r|=(x if p else FULL^x)&(y if q else FULL^y)
    return r
def nm(f): return FULL^f if f&1 else f
TRIV={nm(0)}|{nm(v) for v in IN}
def r0(f): return sum(((f>>(r&~1))&1)<<r for r in range(R))
def deps(f): return r0(f)!=f
def evalc(gs):
    v=list(IN)
    for o,a,b in gs: v.append(ap(o,v[a],v[b]))
    return v
def score(gs):
    v=evalc(gs); vals=set(v)
    miss=sum(1 for t in TG if t not in vals)
    cls={}
    for f in v[4:]:
        if nm(f) not in TRIV: cls.setdefault(nm(f),f)
    img={}
    for k,f in cls.items():
        im=nm(r0(f)); img.setdefault(None if im in TRIV else im,[]).append(k)
    coll=[k for k,f in cls.items() if deps(f) and (nm(r0(f)) in TRIV or len(img[nm(r0(f))])>=2)]
    wires=set(v)|{0,FULL}
    xor_ok=any(nm(T^P)==k for k in coll for P in wires if not deps(P) and P not in (0,FULL)) and \
           any((T^P) in vals for P in wires if not deps(P) and P not in (0,FULL))
    return miss*100+max(0,len(coll)-1)*3+(0 if xor_ok else 5), miss, len(coll), xor_ok
