"""composed SORT(3,2) circuits (3 compare-exchange steps, random SORT(2,2) from the SAT pool) as wres start points."""
import sys, random; sys.path.insert(0,'../weighted')
from common import load
from wres import check, save_json
NETS=[[(0,1),(1,2),(0,1)],[(1,2),(0,1),(1,2)],[(0,2),(0,1),(1,2)],[(0,2),(1,2),(0,1)],[(0,1),(0,2),(1,2)],[(1,2),(0,2),(0,1)]]
pool=load('sort22'); rnd=random.Random(int(sys.argv[1]))
for s in range(int(sys.argv[2])):
    keys=[[l*3+k for l in range(2)] for k in range(3)]; gates=[]
    for i,j in rnd.choice(NETS):
        g2,oi=rnd.choice(pool); node={}
        for l in range(2): node[l*2]=keys[i][l]; node[l*2+1]=keys[j][l]
        for q,(a,b,op) in enumerate(g2):
            node[4+q]=6+len(gates); gates.append((node[a],node[b],[0,op[1],op[0],op[2]]))
        keys[i]=[node[oi[l*2]] for l in range(2)]; keys[j]=[node[oi[l*2+1]] for l in range(2)]
    c=(gates,[keys[k][l] for l in range(2) for k in range(3)]); assert check(c)
    save_json(c,'seed_%d.json'%s); print(s,len(gates))
