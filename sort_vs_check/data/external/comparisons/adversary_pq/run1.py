import sys, itertools, json
from adv import *
def report(name,n,w,gates,outs,tag=None):
    print('==',name,'w=',w,'size',len(gates),'checker 8w-5=',8*w-5,'8w-4=',8*w-4)
    N=n*w; union=set(); fam={}
    best=0
    for (p,q) in [(p,q) for q in range(w) for p in list(range(q+1,w))+[None]]:
        sets=[]
        for L in range(3):
            for x,y in [(a,b) for a in range(3) for b in range(3) if a!=b and a!=L and b!=L]:
                sub,fv=restrict(n,w,L,x,y,p,q)
                al,cl=alive(n,w,gates,sub,fv); sets.append((L,x,y,al,cl))
        mx=max(len(s[3]) for s in sets); mn=min(len(s[3]) for s in sets)
        u=set().union(*[s[3] for s in sets]); union|=u
        sumsz=sum(len(s[3]) for s in sets)
        ctag=''
        if tag:
            from collections import Counter
            c=Counter(tag.get(N+g,'?') for g in sets[0][3]); ctag=dict(c)
        print(f' (p,q)=({p},{q}) alive min/max over 6 roles {mn}/{mx}  classes max {max(s[4] for s in sets)}  union over roles {len(u)} {ctag}')
        fam[(p,q)]=sets
        best=max(best,mx)
    print(' union over all (p,q,roles):',len(union),'of',len(gates),' max single D:',best)
    return fam
if __name__=='__main__':
    for fn in ['../../../twokey/newupper/circ_3_3_N50_s4.json','../../../twokey/newupper/circ_3_4_N72_s21.json']:
        n,w,g,o=load(fn); report(fn.split('/')[-1],n,w,g,o)
    for design in ('ripple','prefix'):
        for w in (2,3,4,5):
            N,w_,g,o,tag=build(w,design)
            if w<=3: print('sorter check',design,w,'bad=',check_sorter(3,w,g,o))
            report(design,3,w,g,o,tag)
