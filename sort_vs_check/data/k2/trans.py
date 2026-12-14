# Search: 2-bit state chain checker for 2-bit keys. Step circuit with G gates.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool
G = int(sys.argv[1]); mode = sys.argv[2] if len(sys.argv)>2 else 'step'
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
D,Z,O = 0,1,2
F = {(c,l,b): V('F',c,l,b) for c in range(3) for l in range(2) for b in range(2)}
# distinct codes for fixed l
for l in range(2):
    for c1,c2 in [(D,Z),(D,O),(Z,O)]:
        d = [V('dif',l,c1,c2,b) for b in range(2)]
        for b in range(2):  # dif_b -> F differ in b
            x,y = F[(c1,l,b)],F[(c2,l,b)]
            cl += [[-d[b],x,y],[-d[b],-x,-y]]
        cl.append(d)
# rows
rows = []
for cj in range(3):
  for lj in range(2):
    for hi in range(2):
      for li in range(2):
        if cj == D: ci = D
        else:
          hj = 1 if cj==O else 0
          ci = (Z if hi==0 else O) if 2*hi+li <= 2*hj+lj else D
        rows.append((cj,lj,hi,li,ci))
NIN = 5  # s1 s2 lj hi li
nodes = NIN + G
def val(r,k): return V('v',r,k)
for r,(cj,lj,hi,li,ci) in enumerate(rows):
    # input values
    for b in range(2):
        cl += [[-val(r,b),F[(cj,lj,b)]],[val(r,b),-F[(cj,lj,b)]]]
    for k,x in [(2,lj),(3,hi),(4,li)]:
        cl.append([val(r,k)] if x else [-val(r,k)])
for g in range(G):
    k = NIN+g
    pairs = [(a,b) for a in range(k) for b in range(a+1,k)]
    sel = [V('s',k,a,b) for a,b in pairs]
    cl.append(sel)
    for i in range(len(sel)):
        for j in range(i+1,len(sel)): cl.append([-sel[i],-sel[j]])
    for (a,b),s in zip(pairs,sel):
        for r in range(len(rows)):
            for va in range(2):
                for vb in range(2):
                    o = V('op',k,va,vb)
                    lits = [-s, val(r,a) if va==0 else -val(r,a), val(r,b) if vb==0 else -val(r,b)]
                    cl += [lits+[-o,val(r,k)], lits+[o,-val(r,k)]]
    # nontrivial op: not constant, not projection
    o = [V('op',k,a,b) for a in range(2) for b in range(2)]
    cl += [[-o[0],-o[1],-o[2],-o[3]],[o[0],o[1],o[2],o[3]]]
# outputs: two outputs = F(ci,li,b)
for b in range(2):
    osel = [V('o',b,k) for k in range(nodes)]
    cl.append(osel)
    for k in range(nodes):
        for r,(cj,lj,hi,li,ci) in enumerate(rows):
            t = F[(ci,li,b)]
            cl += [[-osel[k],-val(r,k),t],[-osel[k],val(r,k),-t]]
# symmetry: dead code for l=0 is 00 (we can xor-relabel each bit uniformly per l? only uniformly across l). F(D,0,b)=0 by negation symmetry of each bit.
for b in range(2): cl.append([-F[(D,0,b)]])
s = Cadical153(bootstrap_with=cl)
res = s.solve()
print('G',G,'SAT' if res else 'UNSAT')
if res:
    m = set(x for x in s.get_model() if x>0)
    for c in range(3):
        print('class',c,[[int(F[(c,l,b)] in m) for b in range(2)] for l in range(2)])
    names = ['s1','s2','lj','hi','li']
    for g in range(G):
        k = NIN+g
        for a in range(k):
            for b in range(a+1,k):
                if V('s',k,a,b) in m:
                    tt = [int(V('op',k,x,y) in m) for x in range(2) for y in range(2)]
                    nm = lambda z: names[z] if z<NIN else 'g%d'%(z-NIN)
                    print('g%d = op%s(%s,%s)'%(g,tt,nm(a),nm(b)))
    for b in range(2):
        for k in range(nodes):
            if V('o',b,k) in m: print('out',b,'=',k)
