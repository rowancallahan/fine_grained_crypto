import sys,glob
sys.path.insert(0,'width')
from nw import tts
from measure import load
for f in sorted(glob.glob('width/out/*.txt')):
    n,w,gates,outs=load(f); N=n*w
    ins,full=tts(N); val=list(ins)
    for a,b in gates: val.append(full^(val[a]&val[b]))
    atoms={0,full}|set(ins)
    mem={v for v in val[N:] if v not in atoms}
    col={i*w for i in range(n)}
    # substitute MSB:=0
    v2=list(ins)
    for p in col: v2[p]=0
    for a,b in gates: v2.append(full^(v2[a]&v2[b]))
    atoms2={0,full}|{ins[p] for p in range(N) if p not in col}
    dead=set(); rd=set()
    for gi,(a,b) in enumerate(gates):
        f_=val[N+gi]
        if f_ in atoms: continue
        if v2[N+gi] in atoms2: dead.add(f_)
        if a in col or b in col: rd.add(f_)
    M1=len({v for v in v2[N:] if v not in atoms2})
    print(f.split('/')[-1],'n',n,'w',w,'M',len(mem),'Mdrop',len(mem)-M1,'dead-to-atom',len(dead),'readers(union)',len(rd),'threshold',5*(n-1)+1)
