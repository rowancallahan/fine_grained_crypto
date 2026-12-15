from adv import *
D='../../../twokey/newupper/'
def fams(w): return [(p,q) for q in range(w) for p in list(range(q+1,w))+[None]]
def study(name,n,w,gates,outs):
    print('==',name,'w',w,'size',len(gates),' 8w-4 =',8*w-4)
    # residual-spec check: restricted circuit sorts the restricted keys
    allok=all(residual_predicted_ok(n,w,gates,outs,L,x,y,p,q) for (p,q) in fams(w) for L in range(3) for (x,y) in [(a,b) for a in range(3) for b in range(3) if a!=b and a!=L and b!=L])
    print(' circuit restricted to every D(p,q,role) sorts the restricted keys:',allok)
    tot=0; U=set(); sets={}
    for (p,q) in fams(w):
        best=None
        for L in range(3):
            for (x,y) in [(a,b) for a in range(3) for b in range(3) if a!=b and a!=L and b!=L]:
                sub,fv=restrict(n,w,L,x,y,p,q); al,cl=alive(n,w,gates,sub,fv)
                ob=observable(n,w,gates,outs,sub,fv)&al
                sets[(p,q,L,x,y)]=(al,ob)
        mx=max((sets[k][0] for k in sets if k[:2]==(p,q)),key=len); mo=max((sets[k][1] for k in sets if k[:2]==(p,q)),key=len)
        print(f'  (p,q)=({p},{q}) max alive {len(mx)}  max alive&observable {len(mo)}  min over roles alive&obs {min(len(sets[k][1]) for k in sets if k[:2]==(p,q))}')
        tot+=len(mx)
    U=set().union(*[v[0] for v in sets.values()]); Uo=set().union(*[v[1] for v in sets.values()])
    print(' sum of max-alive over (p,q):',tot,' union of alive:',len(U),' union alive&observable:',len(Uo),' biggest single (alive/obs):',max(len(v[0]) for v in sets.values()),max(len(v[1]) for v in sets.values()))
    # containment: is every alive set inside some (1,0)-role alive set?
    base=[v[0] for k,v in sets.items() if k[:2]==(1,0)] if w>1 else []
    uni10=set().union(*base)
    nested=[(k[:2]) for k,v in sets.items() if not v[0]<=uni10]
    print(' alive sets not inside union of the (1,0) role-sets:',sorted(set(nested)))
for fn in ['circ_3_3_N50_s4.json']:
    n,w,g,o=load(D+fn); study(fn,n,w,g,o)
for design in ('ripple','prefix'):
    for w in (2,3,4):
        N,w_,g,o,tag=build(w,design)
        if w<=3: assert check_sorter(3,w,g,o)==0,(design,w)
        study(design,3,w,g,o)
