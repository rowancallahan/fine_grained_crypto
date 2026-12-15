"""strategy b: extreme-output handles. For each family, key k, v in {0^w,1^w}:
 under k:=0 the min output (i=0) is const 0; under k:=1 the max output (i=n-1) is const 1.
 H      = #distinct nontrivial (orig) classes among the w extreme output wires that die  (claim B1: =w)
 FC     = #distinct nontrivial classes forced constant by the rigorous backward closure from those output gates
          (gate const value val; the set of input pairs with op==val: if all share a-value => a const, same for b)  (claim B2)
 CONE   = #nontrivial classes in the backward cone of the extreme outputs that are const after restriction (upper bound for any cone argument)
 XM     = #gates in closure that are XOR-type (pairs {00,11} or {01,10}) -> inputs merge (class of later input collapses)
 loss   = total class loss of the fixing.  Claim B3: max over (k,v) of FC >= (2+eps)w or loss from handles >= 4w-2.
usage: python3 strategy_b.py fam.json ..."""
import sys, json
from verify_sl import *
def run(fn):
    c=json.load(open(fn)); n,w=c['n'],c['w']; R=checks(c)
    if not (R['valid'] and R['comp']): print(fn,'skip: valid',R['valid'],'sorter_comp',R['comp']); return
    V,S,FULL,var,wires=R['V'],R['S'],R['FULL'],R['var'],R['wires']; gates=c['gates']
    idx={}
    for i,t in enumerate(wires): idx.setdefault(t,i); idx.setdefault(t^FULL,i)
    cl=lambda t:canon(t,S,FULL)
    triv0={0}|{cl(x) for x in var}
    out=[[idx[R['want'][i*w+j]] for j in range(w)] for i in range(n)]
    print(fn,'n',n,'w',w,'N',R['N'],'2w',2*w,'4w-2',4*w-2)
    res={}
    for k in range(n):
      for val,tag in ((0,'0'),((1<<w)-1,'1')):
        fixed={k*w+j:(val>>(w-1-j))&1 for j in range(w)}
        keep=[a for a in range(1<<V) if all(((a>>v)&1)==b for v,b in fixed.items())]
        S2=len(keep);F2=(1<<S2)-1
        rt=[restrict(t,0,keep) for t in wires]
        isc=lambda i: rt[i] in (0,F2)
        free=[rt[v] for v in range(V) if v not in fixed]
        loss=R['N']-count(rt[V:],free,S2,F2)
        ext=out[0] if tag=='0' else out[n-1]
        # closure
        forced=set(); xm=0; st=list(ext); seen=set()
        for e in ext:
            if isc(e): forced.add(e)
        st=[e for e in ext if isc(e)]
        while st:
            i=st.pop()
            if i<V: continue
            op,a,b=gates[i-V]; val=1 if rt[i]==F2 else 0
            P=[(p,q) for (p,q),f in zip(((0,0),(0,1),(1,0),(1,1)),op) if f==val]
            # constants of inputs wires: a=-1 const 0
            for pos,inp in ((0,a),(1,b)):
                if inp<0: continue
                vals={pq[pos] for pq in P}
                if len(vals)==1 and inp not in forced:
                    forced.add(inp); st.append(inp)
            if set(P) in ({(0,0),(1,1)},{(0,1),(1,0)}): xm+=1
        # cone
        cone=set(); st=list(ext)
        while st:
            i=st.pop()
            if i in cone or i<0: continue
            cone.add(i)
            if i>=V: st+= [x for x in gates[i-V][1:] if x>=0]
        nt=lambda s:len({cl(wires[i]) for i in s if i>=0 and cl(wires[i]) not in triv0 and (i<V or True)})
        H=len({cl(wires[e]) for e in ext if cl(wires[e]) not in triv0 and isc(e)})
        # forced must exclude the key-k fixed vars (trivial anyway since var classes in triv0)
        FC=len({cl(wires[i]) for i in forced if cl(wires[i]) not in triv0})
        CONE=len({cl(wires[i]) for i in cone if cl(wires[i]) not in triv0 and isc(i)})
        res[(k,tag)]=(loss,H,FC,CONE,xm)
        print(f'  k{k}:={tag}: loss {loss:4d}  H {H}  FC {FC}  CONE {CONE}  xorgates {xm}')
    for tag in '01':
        print('  side',tag,'max FC',max(res[(k,tag)][2] for k in range(n)),'max CONE',max(res[(k,tag)][3] for k in range(n)),'min FC',min(res[(k,tag)][2] for k in range(n)))
for f in sys.argv[1:]: run(f)
