"""Construct a full 3-key, w=2 B2 sorter family S whose restriction S3 = S|top0:=0|top1:=0 has a single class of
t'-pure readers (g' = t' xor P) and (target) only g' collapsing under t':=0; then run thinmask.analyse on it.
Full circuit: sel = top0 OR top1; Gen' = comparator sorter on masked inputs (v AND sel); Spec = special circuit (t',i1,a1,b1);
out = (sel AND Gen') OR (NOT sel AND Spec)."""
import sys, json, random, itertools
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/cell33')
seed=int(sys.argv[1]) if len(sys.argv)>1 else 0; random.seed(seed)
# ---- 4-var level (bit0=t', bit1=i1, bit2=a1, bit3=b1)
R=16; FULL=(1<<R)-1
def var(i): return sum(1<<r for r in range(R) if (r>>i)&1)
T,I,A,B=var(0),var(1),var(2),var(3)
def cof(f,v): return tuple((f>>r)&1 for r in range(R) if (r&1)==v)
def deps(f): return cof(f,0)!=cof(f,1)
def pure(f): return deps(f) and len(set(zip(cof(f,1),cof(f,0))))<=2
OPS=[o for o in itertools.product((0,1),repeat=4) if o not in ((0,0,0,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(0,1,0,1),(1,0,1,0))]
def ap(o,x,y):
    r=0
    for k,(p,q) in enumerate(((0,0),(0,1),(1,0),(1,1))):
        if o[k]:
            mx = x if p else FULL^x; my = y if q else FULL^y; r|=mx&my
    return r
def nm(f): return f if not (f&1) else FULL^f
Pc=random.choice([('and',I,A),('or',I,A),('xor',I,A),('lit',B,None),('and',I,B),('and',A,B)])
nodes={T:('in','t'),I:('in','i'),A:('in','a'),B:('in','b')}
if Pc[0]=='lit': P=B
else:
    o={'and':(0,0,0,1),'or':(0,1,1,1),'xor':(0,1,1,0)}[Pc[0]]; P=ap(o,Pc[1],Pc[2]); nodes[P]=('g',o,Pc[1],Pc[2])
G=ap((0,1,1,0),T,P); nodes[G]=('g',(0,1,1,0),T,P)
allowed=lambda f: (not deps(f)) or nm(f)==nm(G) or not pure(f)
maj=lambda x,y,z:(x&y)|(x&z)|(y&z)
targets={'mn':(I&A)&(T|B),'md':(T&(I|A))|((FULL^T)&maj(I,A,B)),'mx':(T&B)|((FULL^T)&(I|A|B))}
frontier=list(nodes)
for depth in range(9):
    new={}
    lst=list(nodes); random.shuffle(lst)
    for x in lst:
        for y in lst:
            if x>=y: continue
            for o in random.sample(OPS,len(OPS)):
                z=ap(o,x,y)
                if z in nodes or z in new or z in (0,FULL) or not allowed(z): continue
                new[z]=('g',o,x,y)
        if len(new)>6000: break
    nodes.update(new)
    if all(v in nodes for v in targets.values()): break
if not all(v in nodes for v in targets.values()): print('not reached'); sys.exit()
# extract
order=[]; seen=set()
def need(f):
    if f in seen or nodes[f][0]=='in': return
    _,o,x,y=nodes[f]; need(x); need(y); seen.add(f); order.append(f)
for v in targets.values(): need(v)
S3=[nodes_f for nodes_f in order]
# collapse count under t':=0 among S3 classes (plus literals)
def r0(f):  # restrict t'=0 -> function in same 16-space
    return sum(((f>>(r&~1))&1)<<r for r in range(R))
def triv(f): return nm(f) in {0, nm(T),nm(I),nm(A),nm(B)}
cls={nm(f):f for f in S3 if not triv(f)}
img={}
for k,f in cls.items(): img.setdefault(None if triv(r0(f)) else nm(r0(f)),[]).append(k)
coll=[k for k,f in cls.items() if deps(f) and (triv(r0(f)) or len(img[nm(r0(f))])>=2)]
print('seed',seed,'P',Pc[0],'Spec gates',len(order),'pure classes',len({nm(f) for f in S3 if pure(f)}),'collapsing dep classes',len(coll))
# ---- full 6-var circuit
gates=[]; V=6
def g(o,a,b): gates.append((tuple(o),a,b)); return V+len(gates)-1
OR=(0,1,1,1); AND=(0,0,0,1); ANDN=(0,0,1,0); MUXDUMMY=None
sel=g(OR,0,2)
masked=[g(AND,v,sel) for v in range(6)]
# Gen': odd-even sort of 3 keys via compare-exchange on 2-bit keys (k = (hi,lo))
def cmpex(k1,k2):
    (h1,l1),(h2,l2)=k1,k2
    # lt = k2 < k1 : (h2<h1) or (h2==h1 and l2<l1)
    a=g((0,0,1,0),h1,h2)          # h1 & ~h2
    e=g((1,0,0,1),h1,h2)          # h1 == h2
    b=g((0,0,1,0),l1,l2)          # l1 & ~l2
    c=g(AND,e,b); sw=g(OR,a,c)    # swap if k1 > k2
    def mux(s,x,y):  # s ? y : x
        p=g(ANDN,x,s); q=g(AND,s,y); return g(OR,p,q)
    lo=(mux(sw,h1,h2),mux(sw,l1,l2)); hi=(mux(sw,h2,h1),mux(sw,l2,l1)); return lo,hi
K=[(masked[0],masked[1]),(masked[2],masked[3]),(masked[4],masked[5])]
K[0],K[1]=cmpex(K[0],K[1]); K[1],K[2]=cmpex(K[1],K[2]); K[0],K[1]=cmpex(K[0],K[1])
gen=[K[0][0],K[0][1],K[1][0],K[1][1],K[2][0],K[2][1]]
# Spec on vars t'=4, i1=1, a1=3, b1=5
vm={T:4,I:1,A:3,B:5}
for f in order:
    _,o,x,y=nodes[f]; vm[f]=g(o,vm[x],vm[y])
spec_out={'mintop':None,'midtop':None,'maxtop':4,'minlo':vm[targets['mn']],'midlo':vm[targets['md']],'maxlo':vm[targets['mx']]}
nsel=None
outs=[]
for k,name in zip(range(6),['mintop','minlo','midtop','midlo','maxtop','maxlo']):
    sg=g(AND,sel,gen[k])
    if spec_out[name] is None: outs.append(sg); continue
    sp=g(ANDN,spec_out[name],sel)
    outs.append(g(OR,sg,sp))
c={'n':3,'w':2,'gates':[list(x) for x in gates],'outputs':outs}
json.dump(c,open(f'iso_{seed}.json','w'))
import thinmask as tm
cc,cols,ok=tm.families(f'iso_{seed}.json')
print(' sorts:',ok,'size',len(gates))
if ok:
    res,_=tm.analyse(f'iso_{seed}.json')
    print(' instances',len(res) if res else 0, 'twokill False:', sum(1 for r in (res or []) if r.get('twokill') is False))
    for r in (res or [])[:3]: print('  ',r)
