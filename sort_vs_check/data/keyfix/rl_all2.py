import os, collections
from phi import *
from lemmak_deg import anf
def tot_rank(B,k,anfF):
    n,w,V=B['n'],B['w'],B['V']; kv={k*w+j for j in range(w)}; t=0
    for a_f in anfF:
        rows=[]
        for j in range(w):
            a=k*w+j; r=0
            for b in range(V):
                if b in kv: continue
                if (a_f>>((1<<a)|(1<<b)))&1: r|=1<<b
            rows.append(r)
        t+=rank(rows)
    return t
cells=collections.defaultdict(lambda:[0,0,10**9]); bad=[]
for fn in files():
    try: c=load(fn)
    except Exception: continue
    if not c or c['n']<3 or c['n']*c['w']>12: continue
    B=build(c)
    if not exact_sorter(B): continue
    n,w,V,FULL=B['n'],B['w'],B['V'],B['FULL']; I0=base(B)
    NV=[B['vt'][v]^FULL for v in range(V)]
    anfF=[anf(min(f,f^FULL),V,None,NV) for f in B['F']]
    allw=[FULL]+B['vt']+list(I0.cls.values())
    for k in range(n):
        tr=tot_rank(B,k,anfF)
        for val in (0,(1<<w)-1):
            I1,M,fx=restrict(B,k,val)
            rl_all=rank(allw)-rank([t&M for t in allw])-w
            cc=cells[(n,w)]; cc[0]+=1
            if rl_all<tr: cc[1]+=1; bad.append((os.path.basename(fn),k,val,rl_all,tr))
            cc[2]=min(cc[2],rl_all-tr)
print({k:v for k,v in cells.items()}); print(bad[:10])
