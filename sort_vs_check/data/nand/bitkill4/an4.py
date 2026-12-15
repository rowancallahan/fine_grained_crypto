import sys, json, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/.claude/worktrees/agent-a213e400cec86497c/sort_vs_check/data/nand/bitkill')
from bklib import *
import constructions as K
MM='/home/user/fine_grained_crypto/.claude/worktrees/agent-a213e400cec86497c/sort_vs_check/data/machine/nand/'
def circs(n,w):
    cs=load_cell(n,w,MM)
    try: cs.append(('net_std',net_circuit(n,w,K.NETS[n])))
    except Exception as e: pass
    ins=[(i,i+1) for j in range(1,n) for i in range(j-1,-1,-1)]
    bub=[(i,i+1) for r in range(n-1) for i in range(n-1-r)]
    for nm,net in (('net_ins',ins),('net_bubble',bub),('net_oem',oem(n)),('net_bitonic',bitonic(n))):
        if all(max(p)<n for p in net) and check_net(n,net): cs.append((nm,net_circuit(n,w,net)))
    return cs
def run(n,w):
    out=[]
    for name,c in circs(n,w):
        N=c.N; M=c.M
        if not hasattr(c,'nV'): c.nV=[M&~v for v in c.V]
        Aset=set(c.V)|{0,M}   # Lean atoms: constants + positive projections
        live=c.live()
        wires=list(range(N))+live
        for k in range(n):
            img={x:c.tt[x] for x in wires}
            for j in range(w):
                p=k*w+j
                nimg={x:rbit(c,f,p) for x,f in img.items()}
                # members: distinct nonatom functions
                cl={}
                for x,f in img.items():
                    if f in Aset: continue
                    cl.setdefault(f,[]).append(x)
                ow=c.outputs[j]; f0=img[ow]
                rec=dict(c=name,k=k,j=j,M=len(cl))
                if f0 in Aset: rec['f0atom']=True
                dead={};groups={}
                for f,ws in cl.items():
                    g=nimg[ws[0]]
                    if g in Aset: dead[f]=g
                    else: groups.setdefault(g,[]).append(f)
                rec['R']=[f for f,g in dead.items() if g==M]
                rec['Z']=[f for f,g in dead.items() if g==0]
                rec['L']=[f for f,g in dead.items() if g not in (0,M)]
                rec['merge']=sum(len(v)-1 for v in groups.values())
                rec['f0']=f0; rec['dead']=dead; rec['groups']=groups
                rec['cl']=cl; rec['img']=img; rec['nimg']=nimg; rec['circ']=c
                out.append(rec)
                img=nimg
    return out
if __name__=='__main__':
    n,w=int(sys.argv[1]),int(sys.argv[2])
    rs=run(n,w)
    st=collections.Counter()
    for r in rs:
        key=(len(r['R']),len(r['Z']),len(r['L']),r['merge'])
        st[key]+=1
    print(n,w,len(rs),'instances; min |R|',min(len(r['R']) for r in rs),'min R+Z+L+merge',min(len(r['R'])+len(r['Z'])+len(r['L'])+r['merge'] for r in rs))
    print('f0 not in Z?',sum(1 for r in rs if r['f0'] not in r['Z']),'f0atom',sum(1 for r in rs if r.get('f0atom')))
    for key,v in sorted(st.items())[:25]: print('R,Z,L,merge',key,v)
    for r in rs:
        if len(r['R'])<=2: print('R<=2',r['c'],r['k'],r['j'],len(r['R']),len(r['Z']),len(r['L']),r['merge'])
