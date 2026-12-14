import json, sys
sys.path.insert(0,'.')
import verify_sl as V
c=json.load(open('opt_2_2.json')); R=V.checks(c); n,w=2,2
names=['x1','x0','y1','y0']
nm={}
for v in range(4): nm[v]=names[v]
for t,(op,a,b) in enumerate(c['gates']):
    A=nm[a]; B=nm[b]; nm[4+t]=f"g{t}"
    print(f"g{t} = op{tuple(op)}({A},{B})", "OUT" if (4+t) in c['outputs'] else "")
print('outputs',[nm[o] for o in c['outputs']])
for k in range(2):
  for val in (0,3):
    fixed={k*w+j:(val>>(w-1-j))&1 for j in range(w)}
    g,f,S2,F2=V.restricted(c,fixed,R['var'],R['wires'],4)
    triv={0}|{V.canon(x,S2,F2) for x in f}; seen={}; dead=[]
    for t,x in enumerate(g):
        key=V.canon(x,S2,F2)
        if key in triv: dead.append(f"g{t}:triv")
        elif key in seen: dead.append(f"g{t}:dup(g{seen[key]})")
        else: seen[key]=t
    print(f"key{k}:={val:02b} dead:",dead)
