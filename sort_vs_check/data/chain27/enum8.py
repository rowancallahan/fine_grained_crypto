"""Enumerate optimal (8-gate) solutions of the Four8 function (V1, inputs t,a,b,c = 0..3) under the
chain_sat.py encoding and classify how t is read. usage: enum8.py [cap]"""
import sys, collections
sys.argv=['chain_sat.py','V1','8']; src=open('chain_sat.py').read().split('t0=time.time()')[0]
exec(src)
cap=5000
s=Cadical153(bootstrap_with=cl); stats=collections.Counter(); n=0
XOR=([0,1,1,0],[1,0,0,1])
while n<cap and s.solve():
    m=set(v for v in s.get_model() if v>0); n+=1
    gates=[]; block=[]
    for g in range(G):
        x=NI+g; ac=[p for p in pairs[x] if V('s',x,*p) in m][0]; f=[int(V('f',x,p,q) in m) for p in (0,1) for q in (0,1)]
        gates.append((x,ac,f)); block.append(-V('s',x,*ac)); block+=[(-V('f',x,p,q) if f[2*p+q] else V('f',x,p,q)) for p in (0,1) for q in (0,1)]
    s.add_clause(block)
    tr=[(x,ac,f) for x,ac,f in gates if 0 in ac]
    kind=tuple(sorted('xor' if f in XOR else 'and' for _,_,f in tr))
    stats[kind]+=1
print('solutions enumerated:',n,'(cap',cap,')')
for k,v in stats.most_common(): print(' t-readers',k,v)
# second pass: per-solution structure
s=Cadical153(bootstrap_with=cl); st2=collections.Counter(); n=0
def tt(gates):
    vals=[[ (r>>(3-i))&1 for r in range(16)] for i in range(4)]
    for x,(a,c),f in gates: vals.append([f[2*vals[a][r]+vals[c][r]] for r in range(16)])
    return vals
def ncls(cols,rows):
    S=set()
    for col in cols:
        v=tuple(col[r] for r in rows)
        if v[0]: v=tuple(1-z for z in v)
        if len(set(v))==1: continue
        S.add(v)
    # remove literals (restricted)
    return S
while s.solve():
    m=set(v for v in s.get_model() if v>0); n+=1
    gates=[]; block=[]
    for g in range(G):
        x=NI+g; ac=[p for p in pairs[x] if V('s',x,*p) in m][0]; f=[int(V('f',x,p,q) in m) for p in (0,1) for q in (0,1)]
        gates.append((x,ac,f)); block.append(-V('s',x,*ac)); block+=[(-V('f',x,p,q) if f[2*p+q] else V('f',x,p,q)) for p in (0,1) for q in (0,1)]
    s.add_clause(block)
    vals=tt(gates)
    for tv in (0,1):
        rows=[r for r in range(16) if (r>>3)&1==tv]
        lits=ncls(vals[1:4],rows)
        S=ncls(vals[4:],rows)-lits
        st2[('t=%d classes'%tv,len(S))]+=1
    tr=[(x,ac) for x,ac,f in gates if 0 in ac]
    other=tuple(sorted('input' if (ac[1] if ac[0]==0 else ac[0])<4 else 'gate' for x,ac in tr))
    st2[('t-reader other operand',other)]+=1
for k,v in sorted(st2.items(),key=str): print(' ',k,v)
