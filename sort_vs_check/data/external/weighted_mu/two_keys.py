"""T6: fix the top bits of TWO keys i<j simultaneously (x_{i,0}:=a, x_{j,0}:=b) in every pool sorter; count forced gate deaths.
 strict deaths  = distinct non-atom member functions that become constant / positive literal (Lean `Dies`)
 merge drop     = |S|-|S'| (deaths + merges + ... all lost members, function count M)   (alpha=1)
 mu0 drop       = drop of class measure mu_0
Death classes: OUT = forced output wire (rank r, bit 0 outputs), FAN = fan-in of a forced output gate, RD = direct reader of a fixed variable,
 OTH = rest. Priority OUT > FAN > RD > OTH.  Forced ranks: (a,b)=(0,0): ranks 0,1; (1,1): n-1,n-2; mixed: 0 and n-1."""
import json,os,statistics,collections
from wmu import *
HERE=os.path.dirname(os.path.abspath(__file__))
pool=json.load(open(os.path.join(HERE,'pool.json')))
def forced_ranks(n,a,b):
    return {0,1} if (a,b)==(0,0) else ({n-1,n-2} if (a,b)==(1,1) else {0,n-1})
rows=[]
for cell,L in pool.items():
    n,w=map(int,cell.split('_')); N=n*w
    for nm,gates,outs in L:
        F=Fam(N,gates,outs)
        for i in range(n):
            for j in range(i+1,n):
                for a in (0,1):
                    for b in (0,1):
                        R=[(i*w,a),(j*w,b)]
                        S0=F.members(); S1=F.members(R)
                        deaths=[f for f in S0 if (lambda g:g==0 or g==F.M or g in F.pos)(F.restr(f,R))]
                        fr=forced_ranks(n,a,b)
                        outw=[outs[r*w] for r in fr]
                        OUTf={F.tt[o] for o in outw if o>=N}
                        FANf=set()
                        for o in outw:
                            if o>=N:
                                for u in F.gates[o-N]:
                                    if u>=N: FANf.add(F.tt[u])
                        RDf={F.tt[N+g] for g,(x,y) in enumerate(F.gates) if {x,y}&{i*w,j*w}}
                        cat=collections.Counter()
                        for f in deaths:
                            cat['OUT' if f in OUTf else 'FAN' if f in FANf else 'RD' if f in RDf else 'OTH']+=1
                        rows.append(dict(cell=cell,circ=nm,i=i,j=j,a=a,b=b,strict=len(deaths),M=len(S0)-len(S1),
                                         mu0=F.mu(S0,0)[0]-F.mu(S1,0)[0],mu05=F.mu(S0,.5)[0]-F.mu(S1,.5)[0],cat=dict(cat)))
json.dump(rows,open(os.path.join(HERE,'two_keys.json'),'w'))
def summ(R,key):
    v=[r[key] for r in R]; m=min(R,key=lambda r:r[key]); return min(v),statistics.median(v),max(v),m
print('cell consts | strict deaths min/med | M-drop (merges counted) min/med | mu0 drop min/med | #<10 strict, #<10 M')
for cell in sorted(pool)+['ALL']:
    for cons in ('00','01','10','11','any'):
        R=[r for r in rows if (cell=='ALL' or r['cell']==cell) and (cons=='any' or f"{r['a']}{r['b']}"==cons)]
        s=summ(R,'strict'); t=summ(R,'M'); u=summ(R,'mu0')
        print(f"{cell:4s} {cons:3s} | {s[0]:3d}/{s[1]:5.1f} | {t[0]:3d}/{t[1]:5.1f} | {u[0]:5.1f}/{u[1]:5.1f} | {sum(r['strict']<10 for r in R)}/{len(R)} , {sum(r['M']<10 for r in R)}/{len(R)}")
print('min instances:')
for cell in sorted(pool):
    R=[r for r in rows if r['cell']==cell]
    m=min(R,key=lambda r:r['strict']); print(cell,'strict min',m['strict'],m['circ'],m['i'],m['j'],m['a'],m['b'],m['cat'])
    m=min(R,key=lambda r:r['M']); print(cell,'M min',m['M'],m['circ'],m['i'],m['j'],m['a'],m['b'],m['cat'])
tot=collections.Counter(); 
for r in rows:
    for k,v in r['cat'].items(): tot[k]+=v
print('death classes total',dict(tot),'instances',len(rows),'mean strict',statistics.mean(r['strict'] for r in rows))
# classes at the minimisers (strict<=min+1)
for cell in sorted(pool):
    R=[r for r in rows if r['cell']==cell]; m=min(r['strict'] for r in R)
    c=collections.Counter()
    for r in R:
        if r['strict']<=m+1:
            for k,v in r['cat'].items(): c[k]+=v
    print(cell,'classes among instances with strict<=min+1:',dict(c))
# compare with sequential single-key restriction: strict deaths of key i top:=a alone + key j top:=b alone (union) 
# ---- overlap with single-bit deaths (a=b=0): pair deaths vs sum of the two single-bit deaths and vs their union
print('single vs pair (consts 00): min over instances of pair strict, of single strict (top bit key i or j alone), union/sum')
def dset(F,S0,R): return {f for f in S0 if (lambda g:g==0 or g==F.M or g in F.pos)(F.restr(f,R))}
stat=[]
for cell,L in pool.items():
    n,w=map(int,cell.split('_')); N=n*w
    for nm,gates,outs in L:
        F=Fam(N,gates,outs); S0=F.members()
        for i in range(n):
            for j in range(i+1,n):
                di=dset(F,S0,[(i*w,0)]); dj=dset(F,S0,[(j*w,0)]); dp=dset(F,S0,[(i*w,0),(j*w,0)])
                stat.append((cell,len(di),len(dj),len(di|dj),len(dp)))
print(' min single',min(min(s[1],s[2]) for s in stat),' min pair',min(s[4] for s in stat),' min(pair-union)',min(s[4]-s[3] for s in stat),' min(pair-(si+sj))',min(s[4]-s[1]-s[2] for s in stat),
      ' max(union-pair)',max(s[3]-s[4] for s in stat),' pair>=union always:',all(s[4]>=s[3] for s in stat))
