import json,sys
from nw import *
rs=[json.loads(l) for l in open('../results.jsonl')]
S22=[r for r in rs if r['kind']=='sort' and r['n']==2 and r['w']==2][0]['circuits'][0]
NETS={2:[(0,1)],3:[(0,1),(1,2),(0,1)],4:[(0,1),(2,3),(0,2),(1,3),(1,2)],
 5:[(0,1),(3,4),(2,4),(2,3),(0,3),(0,2),(1,4),(1,3),(1,2)]}
class C:
    def __init__(s,N): s.N=N; s.g=[]
    def nand(s,a,b): s.g.append((a,b)); return s.N+len(s.g)-1
    def inv(s,a): return s.nand(a,a)
def le_ripple(c,A,B):
    w=len(A); z=None
    for j in range(w-1,-1,-1):
        a,b=A[j],B[j]
        if z is None:
            g=c.nand(a,b); z=c.nand(a,g)
        else:
            g=c.nand(b,z); h=c.nand(a,g); i=c.nand(b,h); jj=c.nand(z,h); z=c.nand(i,jj)
    return z
def swap(c,s,a,b):
    g0=c.nand(s,a); g1=c.nand(s,b); g2=c.nand(a,g0); g3=c.nand(b,g1); g4=c.nand(g1,g2); g5=c.nand(g0,g3)
    return g5,g4
def sorter2(c,A,B,use13=True):
    w=len(A)
    if w==2 and use13:
        wires=list(A)+list(B); base=len(wires)
        # map gate-circuit inputs 0..3 -> wires, gates -> new
        mp=list(wires)
        for a,b in S22['gates']: mp.append(c.nand(mp[a],mp[b]))
        o=[mp[x] for x in S22['outputs']]
        return o[0:2],o[2:4]
    s=le_ripple(c,A,B); mn=[];mx=[]
    for j in range(w):
        m,M=swap(c,s,A[j],B[j]); mn.append(m); mx.append(M)
    return mn,mx
def net(n,w,use13):
    c=C(n*w); keys=[[i*w+j for j in range(w)] for i in range(n)]
    for i,j in NETS[n]: keys[i],keys[j]=sorter2(c,keys[i],keys[j],use13)
    return c.g,[x for k in keys for x in k]
def write(name,n,w,g,o):
    with open('init/%s.txt'%name,'w') as fo:
        fo.write('%d %d %d %d\n'%(n,w,len(g),len(o))); fo.write(' '.join(map(str,o))+'\n')
        for a,b in g: fo.write('%d %d\n'%(a,b))
for n,w in [(3,2),(4,2),(5,2),(3,3),(4,3)]:
    for u in (True,False):
        if w!=2 and u: continue
        g,o=net(n,w,u); ok=verify(n,w,g,o) if n*w<=12 else None
        print(n,w,u,len(g),ok)
        if ok: write('%d_%d__net%s'%(n,w,'13' if u else 'rip'),n,w,g,o)
