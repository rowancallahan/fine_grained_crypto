"""T5.1: inverter / two-input counts of every NAND checker construction in data/machine, and mu_alpha per key-bit.
Syntactic: inverter = gate NAND(y,y); two-input = NAND(u,v) u!=v.  Family-level (dedup, complement classes) from truth tables when N<=16.
Also builds the inverter-free-LSB variant of the chain checker and verifies every circuit exhaustively against the spec."""
import json,glob,os,sys
from wmu import *
HERE=os.path.dirname(os.path.abspath(__file__)); MACH=os.path.abspath(os.path.join(HERE,'..','..','machine'))
sys.path.insert(0,MACH)
import nand_checker as NC
from circ import Circ
def spec_ok(N,n,w,gates,out):
    M,V,t=tts(N,gates)
    exp=0
    for x in range(1<<N):
        ks=[sum(((x>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n)]
        if all(ks[i]<=ks[i+1] for i in range(n-1)): exp|=1<<x
    return t[out]==exp
def gl(c): return [[a,b] for a,b,_ in c.gates]
def chain_inv_free(n,w):
    """chain checker whose LSB step is g=NAND(a,b); r=NAND(a,g) (no inverter in the comparators)"""
    c=Circ(n*w); key=lambda i:[i*w+j for j in range(w)]; rs=[]
    for i in range(n-1):
        A,B=key(i),key(i+1)
        g=c.gate(A[w-1],B[w-1],NC.NAND); r=c.gate(A[w-1],g,NC.NAND)
        for j in range(w-2,-1,-1):
            a,b=A[j],B[j]
            g3=c.gate(a,r,NC.NAND); g4=c.gate(a,g3,NC.NAND); g5=c.gate(r,g3,NC.NAND); g6=c.gate(b,g4,NC.NAND); r=c.gate(g5,g6,NC.NAND)
        rs.append(r)
    c.outputs=[NC.and_tree(c,rs)]; return c
def counts(gates):
    inv=sum(a==b for a,b in gates); return len(gates)-inv,inv
def mu_syn(two,inv,a): return two+a*inv
rows=[]
def add(name,n,w,gates,out):
    two,inv=counts(gates); N=n*w
    r=dict(name=name,n=n,w=w,size=len(gates),two=two,inv=inv)
    if N<=16:
        r['ok']=spec_ok(N,n,w,gates,out)
        F=Fam(N,gates); S=F.members()
        r['fam']={a:F.mu(S,a)[0] for a in ALPHAS}; r['famM']=len(S)
    rows.append(r)
if __name__=='__main__':
    for n in range(2,9):
        for w in range(1,5):
            if n*w>16: continue
            c=NC.chain_checker(n,w); add('chain(proved: LSB via inverter)',n,w,gl(c),c.outputs[0])
            c=chain_inv_free(n,w); add('chain, inverter-free LSB',n,w,gl(c),c.outputs[0])
            if w>=2:
                c=NC.tail_checker(n,w); add('tail',n,w,gl(c),c.outputs[0])
    for f in sorted(glob.glob(os.path.join(MACH,'nand','checker_*.json'))+glob.glob(os.path.join(MACH,'nand','circ_check_*.json'))):
        d=json.load(open(f)); n,w=d['n'],d['w']
        g=[[x[0],x[1]] for x in d['gates']]; out=d['out'] if 'out' in d else d['outputs'][0]
        add(os.path.basename(f)[:-5],n,w,g,out)
    json.dump(rows,open(os.path.join(HERE,'checker_mu.json'),'w'))
    bad=[r['name'] for r in rows if r.get('ok') is False]; print('NOT checkers:',bad)
    # best (min mu_alpha) per cell, over all circuits found, per alpha
    cells=sorted({(r['n'],r['w']) for r in rows})
    print('cell | alpha: min syntactic mu (construction) | per key-bit')
    for (n,w) in cells:
        R=[r for r in rows if (r['n'],r['w'])==(n,w) and r.get('ok',True)]
        line=[]
        for a in ALPHAS:
            b=min(R,key=lambda r:r['two']+a*r['inv']); line.append(f"{b['two']+a*b['inv']:.2f}[{b['name'][:14]}]")
        print((n,w),' '.join(line))
