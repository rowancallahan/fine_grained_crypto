import json,sys,itertools
sys.path.insert(0,'.')
import satenum as SE
# part 1: identity on the sort function
for w in (1,2,3):
    W=w+1; T=SE.targets('sort',2,W)
    ok=True; cnt=0
    for x in range(1<<(2*W)):
        k0,k1=SE.keyvals(x,2,W)
        if (k0&1)!=0 or (k1&1)!=1: continue
        cnt+=1
        a,b=k0>>1,k1>>1
        lsb_min=T[W-1][x]   # output key 0 (min), bit index W-1 = LSB
        if lsb_min!=int(a>b): ok=False
    print('identity w+1=%d (upper bits w=%d): points=%d holds=%s'%(W,w,cnt,ok))
# part 2
circs=json.load(open('circs_2_2_9.json'))
N=4
rows=[]
for c in circs:
    # wires: 0=k0 msb(a),1=k0 lsb,2=k1 msb(b),3=k1 lsb
    val=[None]*(N+len(c['gates']))   # truth table over (a,b): 4-bit int index a*2+b ; None not used
    pt=lambda a,b:2*a+b
    val[0]=sum(1<<pt(a,b) for a in (0,1) for b in (0,1) if a)
    val[2]=sum(1<<pt(a,b) for a in (0,1) for b in (0,1) if b)
    val[1]=0; val[3]=15
    for i,(j,k,f) in enumerate(c['gates']):
        v=0
        for p in range(4):
            if f[2*((val[j]>>p)&1)+((val[k]>>p)&1)]: v|=1<<p
        val[N+i]=v
    out=c['outputs'][1]   # min key, LSB
    target=sum(1<<pt(a,b) for a in (0,1) for b in (0,1) if a>b)
    assert val[out]==target, (val[out],target)
    # cone
    cone=set(); st=[out]
    while st:
        u=st.pop()
        if u>=N and u not in cone:
            cone.add(u); j,k,_=c['gates'][u-N]; st+= [j,k]
    inputs=set([0,2]); 
    triv=set(); dup=set(); seen={}
    consts={0,15}; lits={val[0],15^val[0],val[2],15^val[2]}
    for i in range(len(c['gates'])):
        v=val[N+i]; cv=min(v,15^v)
        if v in consts: triv.add(N+i)
        elif v in lits: triv.add(N+i)
        elif cv in seen: dup.add(N+i)
        else: seen[cv]=N+i
    g=set(range(N,N+len(c['gates'])))
    outside=g-cone
    # live: in cone, not trivial, not duplicate
    live=cone-triv-dup
    rows.append((len(triv),len(dup),len(outside),len(live),len(triv|dup|outside),len(g-(triv|dup|outside))))
print(len(rows),'circuits')
names=['trivial(const/±input)','duplicate(up to compl)','outside cone of out','live (in cone, nontrivial, nondup)','removable (union of three)','survivors (not removable)']
for i,nm in enumerate(names):
    col=[r[i] for r in rows]; print(nm,'min',min(col),'max',max(col))
