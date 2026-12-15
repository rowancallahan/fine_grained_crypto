import sys, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_analyze import *
def cp_set(c, fix):
    """gates whose two input functions restrict to complements on the subcube (=> gate is const 1)."""
    N=c.N; v=c.tts(); rem,rows=restr_rows(N,fix); full=(1<<len(rows))-1
    out=set()
    for k,(a,b) in enumerate(c.gates):
        if (restrict(v[a],rows)^restrict(v[b],rows))==full: out.add(v[N+k])
    lits=set(var_tt(N,q) for q in range(N)); 
    return set(f for f in out if f not in lits and f not in (0,ntt(N)))
rs=[r for r in load() if r['mask']==0 and r['w']>=2]
H=collections.Counter(); minU={}
for r in rs:
    c=r['c']; w=c.w; s=structure(c); fix={0:0,w:0}
    CP=cp_set(c,fix)
    U=s['T']|s['Readers']|s['ConsT']|CP
    assert U<=(s['D'])
    minU[w]=min(minU.get(w,99),len(U)); H[(w,len(U))]+=1
print('min |T ∪ Readers ∪ ConsT ∪ CompPair| per w:',minU)
print(sorted(H.items()))
# restricted to w=2: any circuit with |U|=7 exactly and whether kill==7
