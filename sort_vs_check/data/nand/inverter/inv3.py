import sys, collections
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import an4p
def main(n,w):
    rs=an4p.run(n,w)
    st=collections.Counter(); perinst=[]
    for r in rs:
        c=r['circ']; N=c.N; M=c.M; nimg=r['nimg']; cl=r['cl']; groups=r['groups']; dead=r['dead']
        f2g={}
        for g,fs in groups.items():
            for f in fs: f2g[f]=g
        cons_new=0; cons_merged=0; cons_dies=0
        for f,ws in cl.items():
            if f in dead: continue
            # c1 consumer?
            is_c1=False
            for x in ws:
                a,b=c.gates[x-N]
                if a!=b and (nimg[a]==M or nimg[b]==M): is_c1=True
            if is_c1:
                if len(groups[f2g[f]])>1: cons_merged+=1
                else: cons_new+=1
        perinst.append((cons_new,cons_merged))
        st[(cons_new>0)]+=1
    print(n,w,len(rs),'c1-consumers: instances with >=1 unmerged consumer:',st[True],'; all merged:',st[False])
    print('  min #merged consumers per inst',min(p[1] for p in perinst),' min new',min(p[0] for p in perinst), 'max new',max(p[0] for p in perinst))
for a in [(4,1),(4,2),(4,3),(5,2),(5,3)]: main(*a)
