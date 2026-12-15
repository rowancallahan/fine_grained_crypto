import itertools, random
# vars: t,a,b,e  -> index bits; truth table over 16 points
pts=list(itertools.product([0,1],repeat=4))
def tt(f): return sum(f(*p)<<i for i,p in enumerate(pts))
FULL=(1<<16)-1
T=tt(lambda t,a,b,e:t); A=tt(lambda t,a,b,e:a);B=tt(lambda t,a,b,e:b);E=tt(lambda t,a,b,e:e)
atoms={0,FULL,T,A,B,E}
mem={}  # func -> (x,y)
def nd(x,y):
    r=FULL&~(x&y); 
    if r not in atoms and r not in mem: mem[r]=(x,y)
    return r
def inv(x): return nd(x,x)
def AND(x,y): return inv(nd(x,y))
def OR(x,y): return nd(inv(x),inv(y))
one=FULL
def rho(f): return tt(lambda t,a,b,e:f(a,b,e))
def cnt(a,b,e): return a+b+e
m=rho(lambda a,b,e:cnt(a,b,e)==3)
def build_fn(g):  # ρ-only function as DNF of NANDs
    f=rho(g); 
    if f in atoms: return f
    terms=[]
    for p in itertools.product([0,1],repeat=3):
        if g(*p):
            lits=[ [A,B,E][i] if p[i] else inv([A,B,E][i]) for i in range(3)]
            terms.append(nd(nd(lits[0],lits[1]) and AND(lits[0],lits[1]),lits[2]) if False else AND(AND(lits[0],lits[1]),lits[2]))
    r=terms[0]
    for x in terms[1:]: r=OR(r,x)
    return r
nm=build_fn(lambda a,b,e:cnt(a,b,e)==3)   # m
nnm=inv(nm)
c=nd(T,nm); d=nd(T,nnm); mo=inv(c)
outs=[mo]
random.seed(int(__import__('sys').argv[1]))
def sw(t,a,b,e): return None
for r in (1,2,3):
    o0=rho(lambda a,b,e:cnt(a,b,e)>=4-r)
    er=build_fn(lambda a,b,e:cnt(a,b,e)==3-r)
    # v random rho function
    vf=random.getrandbits(8)
    v=build_fn(lambda a,b,e:(vf>>(a*4+b*2+e))&1)
    s=inv(build_fn(lambda a,b,e:cnt(a,b,e)>=4-r)) if True else 0
    out0=build_fn(lambda a,b,e:cnt(a,b,e)>=4-r)
    z=OR(er,AND(out0,v))
    g=nd(d,er); h=nd(g,z)
    outs.append(nd(inv(out0),h))
# check sorter
for i,p in enumerate(pts):
    t,a,b,e=p; ones=t+a+b+e
    for r in range(4):
        want=1 if ones>=4-r else 0
        assert (outs[r]>>i)&1==want,(r,p)
S=set(mem)
def restrict(f): # t=0
    r=0
    for i,p in enumerate(pts):
        j=pts.index((0,)+p[1:])
        r|=((f>>j)&1)<<i
    return r
NF=len(S); img={restrict(f) for f in S}-atoms
print('NF',NF,'NF0',len(img),'drop',NF-len(img))
dead=[f for f in S if restrict(f) in atoms]; print('dead',len(dead))
