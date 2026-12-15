"""One-loss analysis for Four8 (V1: t,a,b,c; pair keys b,c). For circuits of size G (enumerated up
to CAP): when t:=0 kills exactly one class, does the t=0 image S0 contain an optimal one-bit
3-sorter family (6 classes), and which class is the extra one? usage: wasted.py G CAP"""
import sys, collections, itertools
G=int(sys.argv[1]); CAP=int(sys.argv[2])
from pysat.solvers import Cadical153
# --- optimal SORT(3,1) families: enumerate all 6-gate circuits on (a,b,c) computing AND3,MAJ,OR3
def opt_families():
    sys.argv=['x','6']
    src=open('chain_sat.py').read()
    # build a 3-input variant inline
    from pysat.formula import IDPool; from pysat.card import CardEnc
    NI=3; Gs=6; rows=[[(r>>(2-i))&1 for i in range(3)] for r in range(8)]
    tg=[[a&b&c,(a&b)|(a&c)|(b&c),a|b|c] for a,b,c in rows]
    pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
    for r in range(8):
        for i in range(3): cl.append([V('v',r,i)] if rows[r][i] else [-V('v',r,i)])
    pairs={}
    for g in range(Gs):
        x=NI+g; P=[(a,c) for a in range(x) for c in range(a+1,x)]; pairs[x]=P
        sel=[V('s',x,a,c) for a,c in P]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
        f=lambda p,q,x=x: V('f',x,p,q); cl.append([-f(0,0)])
        for (a,c),s in zip(P,sel):
            for r in range(8):
                for p in (0,1):
                    for q in (0,1):
                        A=V('v',r,a) if p else -V('v',r,a); B=V('v',r,c) if q else -V('v',r,c)
                        cl.append([-s,-A,-B,-f(p,q),V('v',r,x)]); cl.append([-s,-A,-B,f(p,q),-V('v',r,x)])
    for o in range(3):
        sel=[V('o',o,x,p) for x in range(NI,NI+Gs) for p in (0,1)]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
        for x in range(NI,NI+Gs):
            for p in (0,1):
                for r in range(8): cl.append([-V('o',o,x,p), V('v',r,x) if tg[r][o]^p else -V('v',r,x)])
    s=Cadical153(bootstrap_with=cl); fams=set()
    while s.solve():
        m=set(v for v in s.get_model() if v>0)
        cols=[tuple(1 if V('v',r,x) in m else 0 for r in range(8)) for x in range(NI,NI+Gs)]
        fam=frozenset(c if c[0]==0 else tuple(1-z for z in c) for c in cols)
        fams.add(fam)
        s.add_clause([-V('v',r,x) if V('v',r,x) in m else V('v',r,x) for x in range(NI,NI+Gs) for r in range(8)])
    return {f for f in fams if len(f)==6}
FAMS=opt_families()
print('optimal SORT(3,1) class families:',len(FAMS))
OPTCLS=set().union(*FAMS)
sys.argv=['chain_sat.py','V1',str(G)]; exec(open('chain_sat.py').read().split('t0=time.time()')[0])
def nz(v): v=tuple(v); return v if v[0]==0 else tuple(1-z for z in v)
R0=[r for r in range(16) if not (r>>3)&1]
names={}
abc=[[(r>>(2-i))&1 for r in range(8)] for i in range(3)]
a,b,c=abc
for nm,col in [('a&b',[x&y for x,y in zip(a,b)]),('a|b',[x|y for x,y in zip(a,b)]),('a&c',[x&y for x,y in zip(a,c)]),('a|c',[x|y for x,y in zip(a,c)]),
               ('b&c',[x&y for x,y in zip(b,c)]),('b|c',[x|y for x,y in zip(b,c)]),('AND3',[x&y&z for x,y,z in zip(a,b,c)]),('OR3',[x|y|z for x,y,z in zip(a,b,c)]),
               ('MAJ',[(x&y)|(x&z)|(y&z) for x,y,z in zip(a,b,c)]),('a^b',[x^y for x,y in zip(a,b)]),('a^c',[x^y for x,y in zip(a,c)]),('b^c',[x^y for x,y in zip(b,c)]),
               ('XOR3',[x^y^z for x,y,z in zip(a,b,c)])]:
    names[nz(col)]=nm
lits={nz(x) for x in abc}
s=Cadical153(bootstrap_with=cl); st=collections.Counter(); n=0
while n<CAP and s.solve():
    m=set(v for v in s.get_model() if v>0); n+=1; gates=[]; block=[]
    for g in range(G):
        x=NI+g; ac=[p for p in pairs[x] if V('s',x,*p) in m][0]; f=[int(V('f',x,p,q) in m) for p in (0,1) for q in (0,1)]
        gates.append((x,ac,f)); block.append(-V('s',x,*ac)); block+=[(-V('f',x,p,q) if f[2*p+q] else V('f',x,p,q)) for p in (0,1) for q in (0,1)]
    s.add_clause(block)
    vals=[[(r>>(3-i))&1 for r in range(16)] for i in range(4)]
    for x,(p,q),f in gates: vals.append([f[2*vals[p][r]+vals[q][r]] for r in range(16)])
    S={nz(col) for col in vals[4:]}; S={col for col in S if len(set(col))>1 and col not in {nz(v) for v in vals[:4]}}
    S0={nz([col[r] for r in R0]) for col in S}; S0={col for col in S0 if len(set(col))>1 and col not in lits}
    k0=len(S)-len(S0)
    if k0!=1: st[('k0',k0)]+=1; continue
    av=[(r>>2)&1 for r in range(8)]; bv=[(r>>1)&1 for r in range(8)]; cv=[r&1 for r in range(8)]
    P={'bc':[x&y for x,y in zip(bv,cv)],'b|c':[x|y for x,y in zip(bv,cv)],'b^c':[x^y for x,y in zip(bv,cv)]}
    outs={nz([x&y&z for x,y,z in zip(av,bv,cv)]),nz([(x&y)|(x&z)|(y&z) for x,y,z in zip(av,bv,cv)]),nz([x|y|z for x,y,z in zip(av,bv,cv)])}
    merge=set()
    for pn,pc in P.items():
        for tt in itertools.product((0,1),repeat=4):
            col=nz([tt[2*x+y] for x,y in zip(av,pc)])
            if len(set(col))>1 and col not in lits and col!=nz(pc) and col not in outs: merge.add(col)
    full=[[(r>>(3-i))&1 for r in range(16)] for i in range(4)]
    outcols={nz(vals[4+ (o[0]-4)]) for o in []}
    # output classes of F
    Fo=[]
    for r in range(16):
        t_,a_,b_,c_=[(r>>(3-i))&1 for i in range(4)]
        Fo.append([a_&b_&c_,(a_&b_)|(a_&c_)|(b_&c_),a_|b_|c_] if t_==0 else [b_&c_,b_|c_,a_])
    OC={nz([Fo[r][o] for r in range(16)]) for o in range(3)}
    readers={nz(vals[x]) for x,ac,f in gates if 0 in ac}
    dep=[col for col in S if any(col[r]!=col[r|8] for r in range(8))]
    nonout=[col for col in dep if col not in OC and col not in readers]
    imgs=[nz([col[r] for r in R0]) for col in nonout]
    wasted=[im for im in imgs if len(set(im))>1 and im not in lits and im not in OPTCLS]
    st[('k0=1 size',len(S),'dep non-out non-reader',len(nonout),'some image outside OPT',bool(wasted))]+=1
    continue
    cont=[f for f in FAMS if f<=S0]
    if cont:
        extras=tuple(sorted({names.get(e,'other') for f in cont for e in S0-f}))
        st[('k0=1','|S0|',len(S0),'contains optimal family','extra',extras)]+=1
    else:
        st[('k0=1','|S0|',len(S0),'NO optimal family inside')]+=1
print('G',G,'enumerated',n)
for k,v in sorted(st.items(),key=str): print(' ',k,v)
