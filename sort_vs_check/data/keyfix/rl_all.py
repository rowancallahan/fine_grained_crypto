"""identity rl_no = rl_all + q'' - q ; q = dim(U_all/U_no), q'' = dim(U_all|rho / U_no|rho).  data per family: min over families of max-over-fixings."""
import os, collections
from phi import *
def run(B):
    n,w,V,FULL=B['n'],B['w'],B['V'],B['FULL']; I0=base(B); rows=[]
    allw=[FULL]+B['vt']+[t for t in I0.cls.values()]   # all nontrivial classes (outputs incl.)
    Uno=[FULL]+B['vt']+I0.nonout
    for k in range(n):
        for val in (0,(1<<w)-1):
            I1,M,fx=restrict(B,k,val)
            dA=rank(allw); dA1=rank([t&M for t in allw]); dN=rank(Uno); dN1=rank([t&M for t in Uno])
            rl_no=dN-dN1-w; rl_all=dA-dA1-w; q=dA-dN; q2=dA1-dN1
            assert rl_no==rl_all+q2-q
            rows.append((k,val,rl_no,rl_all,q,q2))
    return rows
cells=collections.defaultdict(list)
for fn in files():
    try: c=load(fn)
    except Exception: continue
    if not c or c['n']<3 or c['n']*c['w']>12: continue
    B=build(c)
    if not exact_sorter(B): continue
    rows=run(B); b=max(rows,key=lambda r:r[2])
    cells[(c['n'],c['w'])].append((b[2],b[3],b[4],b[5],max(r[3] for r in rows),min(r[4]-r[5] for r in rows),max(r[4]-r[5] for r in rows),os.path.basename(fn)))
for cell,L in sorted(cells.items()):
    m=min(L); print(cell,len(L),'min fam by best rl_no: (rl_no,rl_all,q,q2,max rl_all,min q-q2,max q-q2)',m[:7],m[7],'| min over fams of best rl_all',min(x[4] for x in L))

# summary of gap rl_all - rl_no and of 4w-rl_all at best fixing, over all families (n>=3)
import collections
gap=collections.Counter(); gapbest=collections.Counter(); worst={}; nfam=0
for fn in files():
    try: c=load(fn)
    except Exception: continue
    if not c or c['n']<3 or c['n']*c['w']>12: continue
    B=build(c)
    if not exact_sorter(B): continue
    rows=run(B); nfam+=1; w=c['w']
    for r in rows: gap[r[3]-r[2]]+=1
    bn=max(r[2] for r in rows); ba=max(r[3] for r in rows)
    gapbest[ba-bn]+=1
    key=(c['n'],w); worst[key]=min(worst.get(key,99), ba-(4*w-2))
print('families',nfam,'gap rl_all-rl_no over all fixings',dict(gap),'| gap of best-fixing maxima',dict(gapbest))
print('min over families of (max rl_all - (4w-2)) per cell',worst)
