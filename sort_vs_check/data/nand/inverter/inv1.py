import sys, collections
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import an4p
def analyze(n,w):
    rs=an4p.run(n,w)
    st=collections.Counter(); out=[]
    for r in rs:
        c=r['circ']; N=c.N; M=c.M; cl=r['cl']; f0=r['f0']
        if f0 not in cl: continue
        nf0=M&~f0
        if nf0 not in cl: continue   # not inverter case
        dead=r['dead']; groups=r['groups']; nimg=r['nimg']
        nd=len(dead); mg=r['merge']
        st[(nd,mg)]+=1
        out.append(r)
    return rs,out,st
if __name__=='__main__':
    n,w=int(sys.argv[1]),int(sys.argv[2])
    rs,out,st=analyze(n,w)
    print(n,w,'inst',len(rs),'inverter',len(out))
    for k,v in sorted(st.items()): print(' (deaths,merges)',k,v)
    print(' min drop inv',min(len(r['dead'])+r['merge'] for r in out) if out else None,
          ' min drop all',min(len(r['dead'])+r['merge'] for r in rs))
