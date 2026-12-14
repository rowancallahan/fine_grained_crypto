import itertools, json, collections
from e1 import analyze
n=4
pairs=list(itertools.combinations(range(n),2))
seen={}; nets=0
for seq in itertools.product(pairs,repeat=5):
    wires=list(range(n)); gates=[]
    for (a,b) in seq:
        x,y=sorted((wires[a],wires[b]))
        gates.append([x,y,[0,0,0,1]]); gates.append([x,y,[0,1,1,1]])
        wires[a]=n+len(gates)-2; wires[b]=n+len(gates)-1
    ok=all(( [ (m>>i)&1 for i in range(n)] ) is not None for m in [0])
    # check sorts all 0/1 inputs: gate values
    good=True
    for m in range(16):
        v=list(((m>>i)&1) for i in range(n))
        for x,y,f in gates: v.append(f[2*v[x]+v[y]])
        o=[v[w] for w in wires]
        if o!=sorted(o): good=False;break
    if not good: continue
    nets+=1
    c=dict(n=4,w=1,gates=gates,outputs=wires)
    r=analyze(c)
    seen.setdefault(r[4],r)
R=list(seen.values()); m=len(R)
ex=collections.Counter(r[2] for r in R)
print(json.dumps(dict(n=4,w=1,s=10,mode='5-comparator networks, exhaustive over 6^5 sequences',sorting_networks=nets,distinct=m,
 frac_sorted=sum(r[0] for r in R)/m,frac_cmp=sum(r[1] for r in R)/m,extra_dist={str(k):v for k,v in sorted(ex.items())},distinct_multisets=len(set(r[3] for r in R)))))
