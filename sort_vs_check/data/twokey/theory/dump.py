import sys,os,json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import numpy as np,tk,kf,peel
from adv_top import to_tk
def dump(c,names):
    w=c['w'];V=2*w;R=1<<V;cols=kf.evaluate(c);r=np.arange(R);bit=lambda v:(r>>(V-1-v))&1
    zi=peel.zero_idx(w,[0]);triv0=kf.trivset(cols[:V]);zero=kf.norm(np.zeros(R,dtype=np.uint8))
    lit={kf.norm(bit(v)[zi].astype(np.uint8)) for v in range(V)}|{zero}
    seen={};first={}
    def cof(t): return [''.join(str(int(t[i])) for i in range(R) if bit(0)[i]==xv and bit(w)[i]==yv) for xv,yv in ((0,0),(0,1),(1,0),(1,1))]
    nm=lambda q:names.get(q,'g%d'%q)
    for gi,(op,ia,ib) in enumerate(c['gates']):
        n=kf.norm(cols[V+gi]);t=cols[V+gi]
        if n in triv0: print(V+gi,'trivial');continue
        if n in first: print(V+gi,'dup of g%d'%first[n]);continue
        first[n]=V+gi;im=kf.norm(t[zi])
        st='DEAD-triv' if im in lit else ('DEAD-merge(g%d)'%seen[im] if im in seen else 'new')
        seen.setdefault(im,V+gi)
        rd='READER' if ia in (0,w) or ib in (0,w) else ''
        print(V+gi,''.join(map(str,op)),nm(ia),nm(ib),rd,st,cof(t))
if __name__=='__main__':
    for f in sys.argv[1:]:
        for line in open(f):
            if line.startswith('{'):
                d=json.loads(line)
                if d.get('circuit'):
                    c=to_tk(d['circuit']);print(f,'outputs',d['circuit']['outputs']);dump(c,{0:'x',1:'a1',2:'y',3:'b1'})
