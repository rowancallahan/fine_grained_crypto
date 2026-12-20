import numpy as np, itertools
import game
from game import L
n=3;NT=8;FULL=255
var=[sum(1<<x for x in range(NT) if (x>>i)&1) for i in range(n)]
ops=[lambda a,b:a&b,lambda a,b:a&~b&FULL,lambda a,b:~a&b&FULL,lambda a,b:(a|b),lambda a,b:a^b]
# exact C via BFS over frozenset of wires, cost = number of gates; f computed if f in wires (or its complement)
from collections import deque
best={}
start=frozenset(var)
seen={start:0}; q=deque([start])
cost={}
def note(S,c):
    for f in S:
        for g in (f,(~f)&FULL):
            if g not in cost or cost[g]>c: cost[g]=c
note(start,0)
for depth in range(1,5):
    nxt=set()
    for S in [s for s,c in seen.items() if c==depth-1]:
        Ls=list(S)
        for a,b in itertools.combinations(Ls,2):
            for op in ops:
                r=op(a,b)
                if r in S or (~r)&FULL in S or r==0 or r==FULL: continue
                T=S|{r}
                if T not in seen: seen[T]=depth; nxt.add(T)
    for T in nxt: note(T,depth)
bad=0
for f in range(256):
    t=np.zeros((2,2,2),dtype=bool)
    for x in range(8):
        t[(x&1),((x>>1)&1),((x>>2)&1)]=(f>>x)&1
    if f not in cost: continue
    l=L(t)
    if l>cost[f]: bad+=1; print("VIOLATION",f,l,cost[f])
print("checked",len(cost),"violations",bad)
