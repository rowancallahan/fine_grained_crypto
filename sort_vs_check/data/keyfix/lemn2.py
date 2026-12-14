"""n=2, general w: B=2w would force every non-output class to survive all 4 extreme fixings (all 2w outputs die under each).
Touch lemma => non-output gates have no variable input. Closure: which outputs are derivable?  usage: lemn2.py w"""
import sys, itertools
n=2; w=int(sys.argv[1]); V=n*w; S=1<<V; FULL=(1<<S)-1
var=[sum(1<<a for a in range(S) if (a>>v)&1) for v in range(V)]
def norm(t): return t^FULL if t&1 else t
want=[0]*(n*w)
for a in range(S):
    ks=sorted(sum(((a>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n))
    for i,k in enumerate(ks):
        for j in range(w):
            if (k>>(w-1-j))&1: want[i*w+j]|=1<<a
OUT={norm(x) for x in want}-{0}
restr=[]
for k in range(n):
    for c in (0,(1<<w)-1):
        restr.append((k,[a for a in range(S) if all(((a>>(k*w+j))&1)==((c>>(w-1-j))&1) for j in range(w))]))
def rkey(t,idx):
    r=0
    for q,a in enumerate(idx):
        if (t>>a)&1: r|=1<<q
    return r^((1<<len(idx))-1) if r&1 else r
RT=[{0}|{rkey(var[v],idx) for v in range(V) if v//w!=k} for k,idx in restr]
def gates(a,b):
    for t in (a^b,a&b,a&(b^FULL),(a^FULL)&b,(a^FULL)&(b^FULL)): yield norm(t)
TRIV={0}|{norm(v) for v in var}
pool=[norm(v) for v in var]; have=set(); good=set(); seenr=[set() for _ in restr]
changed=True
while changed:
    changed=False
    nonvar=[p for p in pool if p not in {norm(v) for v in var}]
    for a,b in itertools.combinations(pool,2):
        isvar=(a in TRIV) or (b in TRIV)
        for t in gates(a,b):
            if t in pool or t in TRIV: continue
            if t in OUT: pool.append(t); have.add(t); changed=True
            elif not isvar:
                ks=[rkey(t,idx) for _,idx in restr]
                if all(k not in RT[r] and k not in seenr[r] for r,k in enumerate(ks)):
                    pool.append(t); good.add(t); changed=True
                    for r,k in enumerate(ks): seenr[r].add(k)
print(f"w={w}: outputs derivable without any non-surviving intermediate: {len(have)} of {len(OUT)}; surviving non-output classes constructible: {len(good)}")
