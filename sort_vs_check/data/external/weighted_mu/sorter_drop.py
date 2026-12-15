"""T5.2 measured: per-bit forced drop in mu_alpha on the verified sorter pools (pool.json = dump of cut_stack/pool.py).
For circuit, key k, c=0, j=0..w-1: S_j = family of the circuit with key k's top j bits := 0 (as in data/nand/BITKILL.md).
 total drop_j  = mu(S_j)-mu(S_{j+1})                    (deaths + merges + polarity/class effects)
 death drop_j  = sum over classes containing a DYING member (non-atom -> const/positive literal) of before-after weight
                 (no merge credit; this is the part the Lean proof forces)
Also reports the tight-case structure: type of output gate mo = min_j (inverter iff ~mo is a member / mo = NAND(t,t))."""
import json,os,sys,statistics
from wmu import *
HERE=os.path.dirname(os.path.abspath(__file__))
pool=json.load(open(os.path.join(HERE,'pool.json')))
def death_drop(F,S,R1,alpha):
    """weight lost by classes with a dying member, no merging credit"""
    M=F.M; cls={}; nl={}
    for f in S:
        if f in F.neg: nl[f]=1; continue
        cls.setdefault(min(f,M&~f),[]).append(f)
    tot=0
    for c,ms in cls.items():
        before=1+alpha*(len(ms)==2); after=0
        dying=[]; surv=[]
        for f in ms:
            g=F.restr(f,R1)
            if g==0 or g==M or g in F.pos: dying.append(f)
            else: surv.append((f,g))
        if not dying: continue
        # survivors of a dying class: complement of a literal-death becomes negated literal (weight alpha)
        for f,g in surv: after+=alpha if g in F.neg else 1   # (const-death complement is const: never survivor)
        tot+=before-after
    for f in nl:
        g=F.restr(f,R1)
        if g==0 or g==M or g in F.pos: tot+=alpha
    return tot
def run():
    out={}; rows=[]
    for cell,L in pool.items():
        n,w=map(int,cell.split('_')); N=n*w
        for nm,gates,outs in L:
            F=Fam(N,gates,outs)
            for k in range(n):
                for j in range(w):
                    R0=[(k*w+t,0) for t in range(j)]; R1=R0+[(k*w+j,0)]
                    S0=F.members(R0); S1=F.members(R1)
                    rec=dict(cell=cell,circ=nm,key=k,j=j,M0=len(S0),M1=len(S1))
                    for a in ALPHAS:
                        rec[f'tot{a}']=F.mu(S0,a)[0]-F.mu(S1,a)[0]
                        rec[f'dth{a}']=death_drop(F,S0,R1,a)
                    # tight-case structure
                    mo=F.tt[outs[j]] if outs[j]>=N else None
                    if mo is not None:
                        mor=F.restr(mo,R0)
                        rec['mo_in_S']=mor in S0 and mor not in F.neg
                        rec['mo_inv']=(F.M&~mor) in S0 or (F.M&~mor) in F.pos or (F.M&~mor) in F.neg
                    rows.append(rec)
    json.dump(rows,open(os.path.join(HERE,'sorter_drop.json'),'w'))
    return rows
if __name__=='__main__':
    rows=run()
    cells=sorted({r['cell'] for r in rows})
    print('cell  alpha | min total drop (circ,key,j) | median | min death-only | median | #inst')
    for cell in cells+['ALL']:
        R=[r for r in rows if cell=='ALL' or r['cell']==cell]
        for a in ALPHAS:
            t=min(R,key=lambda r:r[f'tot{a}']); d=min(R,key=lambda r:r[f'dth{a}'])
            print(f"{cell:5s} a={a:<4} | {t[f'tot{a}']:6.2f} ({t['circ']},k{t['key']},j{t['j']}) | {statistics.median(r[f'tot{a}'] for r in R):6.2f} | {d[f'dth{a}']:6.2f} ({d['circ']},k{d['key']},j{d['j']}) | {statistics.median(r[f'dth{a}'] for r in R):6.2f} | {len(R)}")
    # sanity: alpha=1 total drop equals M0-M1
    assert all(abs(r['tot1']-(r['M0']-r['M1']))<1e-9 for r in rows)
    # per-key sums (all w bits of one key): min over (circ,key)
    from collections import defaultdict
    ks=defaultdict(lambda:defaultdict(float))
    for r in rows:
        for a in ALPHAS: ks[(r['cell'],r['circ'],r['key'])][a]+=r[f'tot{a}']
    print('per-key total drop (sum over its w bits), min over (circ,key), per bit:')
    for cell in cells:
        n,w=map(int,cell.split('_'))
        print(cell,{a:round(min(v[a] for k,v in ks.items() if k[0]==cell)/w,2) for a in ALPHAS})
    # inverter-tight stats at j with mo
    for cell in cells:
        R=[r for r in rows if r['cell']==cell and 'mo_inv' in r]
        print(cell,'instances',len(R),'mo has complement in family/atoms (inverter-type) :',sum(r['mo_inv'] for r in R))
