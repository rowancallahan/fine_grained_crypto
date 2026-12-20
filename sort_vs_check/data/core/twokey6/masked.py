"""M (fully masked pairs) and X_j (XOR-type single-bit readers of pair j), before and after the best tie of each pair.
A pair j is masked if every reader of a_j or b_j is XOR-type and no gate reads both.
Residual circuit: degenerate gates are aliased to their surviving input / literal / constant."""
import pickle,glob; from tk import *
from collections import Counter
from an import restrict_fam
n=6; XOR=(1,1,0)
def stats(gates, ninp, w, alias=None):
    # alias: dict node -> ('lit', var) | ('const',) | ('node', node) for degenerate gates in residual
    res={}
    for j in range(w):
        xa,xb=2*j,2*j+1; X=0; both=0; allx=True; readers=0
        for k,(a,b,op) in enumerate(gates):
            node=ninp+k
            if alias and node in alias: continue
            ins=[alias.get(a,('node',a))[1] if alias and a in alias and alias[a][0]!='const' else (None if alias and a in alias else a) for a in (a,b)]
            r=[v for v in ins if v in (xa,xb)]
            if not r: continue
            readers+=1
            if len(set(r))==2: both+=1; allx=False
            elif op==XOR: X+=1
            else: allx=False
        res[j]=(X, readers>0 and allx and both==0)
    return res
def resolve(alias,x):
    while x in alias and alias[x][0]=='node': x=alias[x][1]
    return x
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
Mtab=Counter(); XT=Counter(); P2=Counter()
for f,g in fams.items():
    st=stats(g,n,3); Mtab[sum(1 for j in st if st[j][1])]+=1
    for j in range(3): XT[(j,st[j][0])]+=1
    tts=lib.evalc(n,g)
    for j in range(3):
        xa,xb=2*j,2*j+1
        for c in (0,1):
            fix={xa:c,xb:c}
            # residual: functions on remaining 4 vars; map each node to alias
            raw,_=restrict_fam(tts,n,fix); keep=[i for i in range(n) if i not in fix]
            lit={}
            for idx,i in enumerate(keep):
                v=sum(1<<r for r in range(16) if (r>>idx)&1); lit[v]=i; lit[(~v)&0xFFFF]=i
            alias={}
            for k,(a,b,op) in enumerate(g):
                node=n+k; t=raw[node]
                if t in (0,0xFFFF): alias[node]=('const',)
                elif t in lit: alias[node]=('lit',lit[t])
                else:
                    for inp in (a,b):
                        if inp>=n and (raw[inp]==t or raw[inp]==(~t)&0xFFFF) and inp not in alias: alias[node]=('node',inp); break
                        if inp>=n and inp in alias and alias[inp][0]=='node' and (raw[inp]==t or raw[inp]==(~t)&0xFFFF): alias[node]=('node',resolve(alias,inp)); break
            # gates of residual: non-aliased gates with inputs resolved
            gl=[]; 
            for k,(a,b,op) in enumerate(g):
                node=n+k
                if node in alias: continue
                ins=[]
                for x in (a,b):
                    if x<n: ins.append(x if x not in fix else None)
                    else:
                        x=resolve(alias,x)
                        if x in alias: ins.append(alias[x][1] if alias[x][0]=='lit' else None)
                        else: ins.append(x)
                gl.append((ins,op))
            for jj in range(3):
                if jj==j: continue
                ya,yb=2*jj,2*jj+1; X2=0; both=0; allx=True; rd=0
                for ins,op in gl:
                    r=[v for v in ins if v in (ya,yb)]
                    if not r: continue
                    rd+=1
                    if len(set(r))==2: both+=1; allx=False
                    elif op==XOR: X2+=1
                    else: allx=False
                M2 = rd>0 and allx and both==0
                P2[(j,jj,'dX=%+d'%(X2-st[jj][0]),'masked' if M2 else '-', 'was masked' if st[jj][1] else '')]+=1
print('M (masked pairs) per family:',sorted(Mtab.items()))
print('X_j distribution (level, X):',sorted(XT.items()))
print('P2: (tied j, other pair, change in X, masked after?, masked before?): count')
for k,v in sorted(P2.items()): print(' ',k,v)
