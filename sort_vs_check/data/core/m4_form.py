import json,sys,itertools
OPS={}
def wires(d):
    n,w=d['n'],d['w']; N=n*w
    rows=list(itertools.product([0,1],repeat=N))
    vals=[[r[i] for r in rows] for i in range(N)]
    for a,b,tt in d['gates']:
        vals.append([tt[2*x+y] for x,y in zip(vals[a],vals[b])])
    return n,w,N,rows,vals
def pos_of(n,w,N,vals,v):
    # positions j such that wire v always equals some input bit at position j (key i bit j = index i*w+j ?)
    res=[]
    for j in range(w):
        idx=[i*w+j for i in range(n)]
        if all(any(v[r]==vals[k][r] for k in idx) for r in range(len(v))): res.append(j)
    return res
d=json.load(open(sys.argv[1])); n,w,N,rows,vals=wires(d)
print(sys.argv[1],'size',d['size'])
for g,(a,b,tt) in enumerate(d['gates']):
    v=vals[N+g]
    print(f"g{N+g} = {tt}({a},{b})  data-pos={pos_of(n,w,N,vals,v)}", '<- out' if N+g in d['outputs'] else '')
print('outputs',d['outputs'])
