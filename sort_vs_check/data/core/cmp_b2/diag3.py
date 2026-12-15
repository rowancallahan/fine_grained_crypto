from sch import *
w=5
f,U=run(w,minn=3)
# name functions by recovering restriction path: do BFS with paths
from collections import deque
names=[f"a{i}" for i in range(w)]+[f"b{i}" for i in range(w)]
q=deque([(f,tuple(names),())]); seen={key(f)}
found=[]
while q:
    t,nm,path=q.popleft()
    if t.ndim<4: continue
    if not pairprop(t) and t.ndim>=5:
        for i in range(t.ndim):
            rs=[restrict(t,i,c) for c in (0,1)]
            if all(pairprop(r) for r in rs):
                found.append((t.ndim,nm[i],path,[nm[j] for j in range(t.ndim)]))
    for i in range(t.ndim):
        for c in (0,1):
            x=restrict(t,i,c)
            if key(x) not in seen:
                seen.add(key(x)); q.append((x,nm[:i]+nm[i+1:],path+((nm[i],c),)))
found.sort(key=lambda z:(-z[0],len(z[2])))
print(len(found))
for z in found[:8]: print(z)
