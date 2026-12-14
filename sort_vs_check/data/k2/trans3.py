# Step circuit search: state S_j = F(alive_{<j-1}, k_{j-1}, k_j) (2 bits, any function, SAT-chosen).
# Step: inputs s1,s2,h_j,l_j,h_{j+1},l_{j+1}; outputs F(alive_{<j-1} & k_{j-1}<=k_j, k_j, k_{j+1}).
# Optional: init circuit (keys 1,2 -> F(1,k1,k2)) with Gi gates, final circuit (s, k_{n-1}, k_n -> alive_{<n-1} & k_{n-2}<=k_{n-1} & k_{n-1}<=k_n)... with Gf gates.
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
Gs, Gi, Gf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
SB = int(sys.argv[4]) if len(sys.argv)>4 else 2
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
F = lambda a,kp,kc,b: V('F',a,kp,kc,b)
def circuit(tag, nin, G, rows, outs):
    """rows: list of (inputs: list of literal-or-bool, targets: list of literal-or-bool). outs = number of outputs"""
    nodes = nin+G
    def val(r,k): return V(tag,'v',r,k)
    def eq(x, t):  # x var, t literal or bool
        if t is True: return [[x]]
        if t is False: return [[-x]]
        return [[-x,t],[x,-t]]
    for r,(ins,tg) in enumerate(rows):
        for k,t in enumerate(ins): cl.extend(eq(val(r,k),t))
    for g in range(G):
        k = nin+g
        pairs = [(a,b) for a in range(k) for b in range(a+1,k)]
        sel = [V(tag,'s',k,a,b) for a,b in pairs]
        cl.append(sel)
        for i in range(len(sel)):
            for j in range(i+1,len(sel)): cl.append([-sel[i],-sel[j]])
        for (a,b),s in zip(pairs,sel):
            for r in range(len(rows)):
                for va in range(2):
                    for vb in range(2):
                        o = V(tag,'op',k,va,vb)
                        lits = [-s, val(r,a) if va==0 else -val(r,a), val(r,b) if vb==0 else -val(r,b)]
                        cl.extend([lits+[-o,val(r,k)], lits+[o,-val(r,k)]])
        o = [V(tag,'op',k,a,b) for a in range(2) for b in range(2)]
        cl.extend([[-o[0],-o[1],-o[2],-o[3]],[o[0],o[1],o[2],o[3]]])
        # o00 = 0 normal form not imposed (outputs may need complement)
    for b in range(outs):
        osel = [V(tag,'o',b,k) for k in range(nodes)] + [V(tag,'oneg',b,k) for k in range(nodes)]
        cl.append(osel)
        for k in range(nodes):
            for r,(ins,tg) in enumerate(rows):
                t = tg[b]
                for neg in (0,1):
                    s = V(tag,'o' if not neg else 'oneg',b,k)
                    x = val(r,k)
                    if t is True or t is False:
                        want = t ^ bool(neg)
                        cl.append([-s, x] if want else [-s,-x])
                    else:
                        if not neg: cl.extend([[-s,-x,t],[-s,x,-t]])
                        else: cl.extend([[-s,x,t],[-s,-x,-t]])
    return val
keys = [(h,l) for h in range(2) for l in range(2)]
le = lambda p,q: 2*p[0]+p[1] <= 2*q[0]+q[1]
# step
rows = []
for a in range(2):
  for kp in keys:
    for kc in keys:
      for kn in keys:
        ins = [F(a,kp,kc,b) for b in range(SB)] + [bool(kc[0]),bool(kc[1]),bool(kn[0]),bool(kn[1])]
        a2 = a and le(kp,kc)
        tg = [F(int(a2),kc,kn,b) for b in range(SB)]
        rows.append((ins,tg))
circuit('st', SB+4, Gs, rows, SB)
# init: from k1,k2 -> F(1,k1,k2)
if Gi >= 0:
    rows = []
    for k1 in keys:
        for k2 in keys:
            rows.append(([bool(k1[0]),bool(k1[1]),bool(k2[0]),bool(k2[1])], [F(1,k1,k2,b) for b in range(SB)]))
    circuit('in', 4, Gi, rows, SB)
# final: from s=F(a,kp,kc), kc raw, kn raw -> a & kp<=kc & kc<=kn
if Gf == 99:
    for kc in keys:
      outs = {}
      for a in range(2):
        for kp in keys:
          outs[(a,kp)] = [a and le(kp,kc) and le(kc,kn) for kn in keys]
      L = list(outs)
      for i in range(len(L)):
        for j in range(i+1,len(L)):
          if outs[L[i]] != outs[L[j]]:
            d=[V('dd',kc,L[i],L[j],b) for b in range(SB)]
            for b in range(SB):
              x,y=F(L[i][0],L[i][1],kc,b),F(L[j][0],L[j][1],kc,b)
              cl.extend([[-d[b],x,y],[-d[b],-x,-y]])
            cl.append(d)
elif Gf >= 0:
    rows = []
    for a in range(2):
      for kp in keys:
        for kc in keys:
          for kn in keys:
            ins = [F(a,kp,kc,b) for b in range(SB)] + [bool(kc[0]),bool(kc[1]),bool(kn[0]),bool(kn[1])]
            rows.append((ins,[bool(a and le(kp,kc) and le(kc,kn))]))
    circuit('fi', SB+4, Gf, rows, 1)
s = Cadical153(bootstrap_with=cl)
res = s.solve()
print('Gs,Gi,Gf,SB',Gs,Gi,Gf,SB,'SAT' if res else 'UNSAT', flush=True)
if res:
    m = set(x for x in s.get_model() if x>0)
    for b in range(SB):
        print('F bit',b, ''.join(str(int(F(a,kp,kc,b) in m)) for a in range(2) for kp in keys for kc in keys), '(order a,kp,kc)')
    def show(tag,nin,G,names):
        nodes=nin+G
        nm = lambda z: names[z] if z<nin else 'g%d'%(z-nin)
        for g in range(G):
            k=nin+g
            for a in range(k):
                for b in range(a+1,k):
                    if V(tag,'s',k,a,b) in m:
                        tt=''.join(str(int(V(tag,'op',k,x,y) in m)) for x in range(2) for y in range(2))
                        print(' %s.g%d = [%s](%s,%s)'%(tag,g,tt,nm(a),nm(b)))
        for b in range(4):
            for k in range(nodes):
                if V(tag,'o',b,k) in m: print(' %s.out%d = %s'%(tag,b,nm(k)))
                if V(tag,'oneg',b,k) in m: print(' %s.out%d = NOT %s'%(tag,b,nm(k)))
    sn = ['s%d'%b for b in range(SB)]+['hc','lc','hn','ln']
    show('st',SB+4,Gs,sn)
    if Gi>=0: show('in',4,Gi,['h1','l1','h2','l2'])
    if 0<=Gf<99: show('fi',SB+4,Gf,sn)
