"""Pool of NAND sorters per cell (n,w): machine-motif, keykill, keystep_adv, networks, bucket. Dedup by gate list; exhaustive sort check."""
import sys, os
HERE=os.path.dirname(os.path.abspath(__file__))
ND=os.path.abspath(os.path.join(HERE,'..','..','nand'))
MM=os.path.abspath(os.path.join(ND,'..','machine','nand'))+'/'
sys.path[:0]=[os.path.join(ND,'bitkill'),ND,os.path.join(ND,'keykill'),os.path.join(ND,'bitkill_bucket')]
import bklib
from bklib import C
def pool(n,w,bucket=True):
    out=bklib.load_cell(n,w,MM)
    import constructions as K
    try:
        out.append(('net_std',bklib.net_circuit(n,w,K.NETS[n])))
        ins=[(i,i+1) for j in range(1,n) for i in range(j-1,-1,-1)]
        bub=[(i,i+1) for r in range(n-1) for i in range(n-1-r)]
        for nm,net in (('net_ins',ins),('net_bubble',bub),('net_oem',bklib.oem(n)),('net_bitonic',bklib.bitonic(n))):
            if all(max(p)<n for p in net) and bklib.check_net(n,net): out.append((nm,bklib.net_circuit(n,w,net)))
    except Exception as e: print('net skip',e)
    if bucket:
        try:
            import bbuild
            for nm,b2,lz in bbuild.circuits(n,w)+bbuild.b2json(n,w): out.append((nm,lz.build()))
        except Exception as e: print('bucket skip',repr(e))
    seen={}; res=[]
    for nm,c in out:
        key=(tuple(map(tuple,c.gates)),tuple(c.outputs))
        if key in seen: continue
        seen[key]=nm
        if not bklib.sorts_exh(c): print('NOSORT',nm); continue
        res.append((nm,c))
    return res
if __name__=='__main__':
    for n,w in ((3,2),(3,3),(4,2),(4,3)):
        P=pool(n,w); print(n,w,len(P),[ (nm,len(c.gates)) for nm,c in P])
