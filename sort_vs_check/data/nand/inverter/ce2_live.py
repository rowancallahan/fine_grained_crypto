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
    sfun=build_fn(lambda a,b,e:cnt(a,b,e)<4-r)
    zf=build_fn(lambda a,b,e:cnt(a,b,e)==3-r or (cnt(a,b,e)>=4-r and (vf>>(a*4+b*2+e))&1))
    g=nd(d,er); h=nd(g,zf)
    outs.append(nd(sfun,h))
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
# live filter
live=set(); st=list(outs)
while st:
    f=st.pop()
    if f in atoms or f in live: continue
    live.add(f); x,y=mem[f]; st+=[x,y]
Sl=live
img=set(restrict(f) for f in Sl)-atoms
dead=[f for f in Sl if restrict(f) in atoms]
print('LIVE NF',len(Sl),'img',len(img),'drop',len(Sl)-len(img),'dead',len(dead))
names={T:'t',A:'a',B:'b',E:'e',0:'0',FULL:'1'}
def nm_(f):
    if f in names: return names[f]
    return 'f%d'%(sorted(Sl).index(f)) if f in Sl else '?'
def kind(f):
    r=restrict(f)
    return 'D' if r in atoms else ''
grp={}
for f in Sl:
    r=restrict(f)
    if r in atoms: continue
    grp.setdefault(r,[]).append(f)
print('deaths',[nm_(f) for f in dead])
for f in dead:
    x,y=mem[f]; print(' dead',nm_(f),'=NAND(',nm_(x),nm_(y),')','->',restrict(f)==0 and '0' or (restrict(f)==FULL and '1' or 'lit'))
for r,fs in grp.items():
    if len(fs)>1:
        print('merge group:')
        for f in fs:
            x,y=mem[f]
            def d(z): 
                rz=restrict(z); return nm_(z)+('[->1]' if rz==FULL else '[->0]' if rz==0 else '[=%s]'%nm_(rz) if rz in Sl or rz in names else '[->new]') if z not in atoms else nm_(z)+('[->0]' if z==T else '')
            print('   ',nm_(f),'=NAND(',d(x),d(y),')', 'inv' if x==y else '')
