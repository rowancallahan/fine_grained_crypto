"""Four8 (V1; inputs t,a,b,c = 0..3; singled low a, pair keys b,c): enumerate irredundant circuits of
size G (chain_sat.py encoding + blocking clauses, up to CAP) and tabulate structural statistics.
usage: invariant.py G CAP"""
import sys, collections
G=int(sys.argv[1]); CAP=int(sys.argv[2])
sys.argv=['chain_sat.py','V1',str(G)]; exec(open('chain_sat.py').read().split('t0=time.time()')[0])
def ev(gates):
    vals=[[(r>>(3-i))&1 for r in range(16)] for i in range(4)]
    for x,(a,c),f in gates: vals.append([f[2*vals[a][r]+vals[c][r]] for r in range(16)])
    return vals
def nz(v): v=tuple(v); return v if v[0]==0 else tuple(1-z for z in v)
R0=[r for r in range(16) if not (r>>3)&1]; R1=[r for r in range(16) if (r>>3)&1]
def proj(col,rows): return nz([col[r] for r in rows])
lit0={proj([(r>>(3-i))&1 for r in range(16)],R0) for i in range(1,4)}
def cls(cols,rows,lits):
    S={proj(c,rows) for c in cols}; return {c for c in S if len(set(c))>1 and c not in lits}
full=[[(r>>(3-i))&1 for r in range(16)] for i in range(4)]
pair_and=proj([full[2][r]&full[3][r] for r in range(16)],R0); pair_or=proj([full[2][r]|full[3][r] for r in range(16)],R0)
s=Cadical153(bootstrap_with=cl); st=collections.Counter(); n=0
while n<CAP and s.solve():
    m=set(v for v in s.get_model() if v>0); n+=1; gates=[]; block=[]
    for g in range(G):
        x=NI+g; ac=[p for p in pairs[x] if V('s',x,*p) in m][0]; f=[int(V('f',x,p,q) in m) for p in (0,1) for q in (0,1)]
        gates.append((x,ac,f)); block.append(-V('s',x,*ac)); block+=[(-V('f',x,p,q) if f[2*p+q] else V('f',x,p,q)) for p in (0,1) for q in (0,1)]
    s.add_clause(block)
    vals=ev(gates); gcols=vals[4:]
    S={nz(c) for c in gcols}; S={c for c in S if len(set(c))>1 and c not in {nz(full[i]) for i in range(4)}}
    S0=cls(gcols,R0,lit0)
    A={c for c in S if all(c[r]==c[r|8] for r in range(8))}   # t-free (t is bit 3 of row index)
    lit1={proj([(r>>(3-i))&1 for r in range(16)],R1) for i in range(1,4)}
    S1=cls(gcols,R1,lit1); U=S0|S1
    k0=len(S)-len(S0); e0=len(S0)-6
    rd=sum(1 for x,ac,f in gates if 0 in ac)
    pa=(pair_and in S0)+(pair_or in S0)
    pA=sum(1 for p in (pair_and,pair_or) if p in {proj(c,R0) for c in A})
    XOR=([0,1,1,0],[1,0,0,1]); rt=tuple(sorted('x' if f in XOR else 'a' for x,ac,f in gates if 0 in ac))
    Dn=len(S)-len(A)
    st[('N',len(S),'D',Dn,'readers',rt,'D>=5',Dn>=5)]+=1
print('G',G,'enumerated',n,'cap',CAP)
for k,v in sorted(st.items()): print(' ',k,v)
