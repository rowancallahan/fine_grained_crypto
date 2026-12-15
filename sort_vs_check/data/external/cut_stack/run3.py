"""Part 3: merge case. For every restriction x_b:=c (single bit, every key/bit/constant) of every pool circuit:
inverter-consumers = gates g=NAND(d,y) with restricted(d)==1 (d const-1 wire), restricted(y) nonconstant => restricted g = not y.
 inv_atom : not y is an atom/literal (g dies anyway)    inv_merge: g's restricted function equals another surviving gate's (merge death)
 inv_free : non-atom and unmerged (a genuine surviving inverter, no extra death)
Also: r = # distinct non-atom nonconst restricted OUTPUT functions (up to complement) that must exist;  D' = # distinct such functions (mod complement) among restricted gates;  L' = # gates that are neither const nor atom."""
import json
from cutlib import *
from pool import pool
res={}
for n,w in ((3,2),(3,3),(4,2),(4,3)):
    for nm,c in pool(n,w):
        a=A(c); N=a.N; tot=dict(restr=0,inv=0,inv_atom=0,inv_merge=0,inv_free=0,inv_y_dup=0,restr_with_free=0,merge_deaths=0,merge_deaths_inv=0,
                                 r_sum=0,Dp_sum=0,Lp_sum=0,slack_min=10**9,Dp_eq_Lp=0)
        for p in range(N):
            for cv in (0,1):
                R=[(p,cv)]; rt=[a.restr(a.tt[x],R) for x in range(N+len(c.gates))]
                grp={}
                for x in a.G:
                    f=rt[x]
                    if not a.isdead(f): grp.setdefault(f,[]).append(x)
                alive=[x for xs in grp.values() for x in xs]
                comp=lambda f:min(f,a.M&~f)
                Dp=len({comp(f) for f in grp}); Lp=len(alive)
                outs={comp(rt[o]) for o in c.outputs if not a.isdead(rt[o])}
                tot['restr']+=1; tot['r_sum']+=len(outs); tot['Dp_sum']+=Dp; tot['Lp_sum']+=Lp
                tot['slack_min']=min(tot['slack_min'],Dp-len(outs)); tot['Dp_eq_Lp']+=(Dp==Lp)
                md=sum(len(xs)-1 for xs in grp.values()); tot['merge_deaths']+=md
                free=0; mg=0
                for g,(u,v) in enumerate(c.gates):
                    x=N+g
                    for d,y in ((u,v),(v,u)):
                        if d!=y and rt[d]==a.M and rt[y] not in (0,a.M):
                            tot['inv']+=1; f=rt[x]
                            if a.isdead(f): tot['inv_atom']+=1
                            elif len(grp[f])>1: tot['inv_merge']+=1; mg+=1
                            else: tot['inv_free']+=1; free+=1
                            if rt[y] in grp and len(grp[rt[y]])>1: tot['inv_y_dup']+=1
                            break
                tot['restr_with_free']+=(free>0); tot['merge_deaths_inv']+=mg
        res[f'{n}_{w}/{nm}']=dict(gates=len(c.gates),**tot)
json.dump(res,open('out_part3.json','w'))
for cell in ('3_2','3_3','4_2','4_3'):
    L=[v for k,v in res.items() if k.startswith(cell+'/')]
    S=lambda f:sum(v[f] for v in L)
    print(cell,'circ',len(L),'restr',S('restr'),'inv',S('inv'),'atom %.2f merge %.2f free %.2f'%(S('inv_atom')/S('inv'),S('inv_merge')/S('inv'),S('inv_free')/S('inv')),
     '| restr with a free inverter %.2f'%(S('restr_with_free')/S('restr')),'| circuits with 0 merged-inv:',sum(v['inv_merge']==0 for v in L),
     '| mean r %.1f D\' %.1f L\' %.1f'%(S('r_sum')/S('restr'),S('Dp_sum')/S('restr'),S('Lp_sum')/S('restr')),'min slack(D\'-r)',min(v['slack_min'] for v in L),'#restr D\'==L\' (no dup fns at all):',S('Dp_eq_Lp'))
    # minimal-size circuit
    m=min(((k,v) for k,v in res.items() if k.startswith(cell+'/')),key=lambda t:t[1]['gates']); print('   smallest',m[0],m[1]['gates'],{k:m[1][k] for k in ('inv','inv_atom','inv_merge','inv_free','restr_with_free','restr')})
