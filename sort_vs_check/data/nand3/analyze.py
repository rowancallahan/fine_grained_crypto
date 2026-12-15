import sys, json, itertools, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
PATS=[(a,b,c) for a in (0,1) for b in (0,1) for c in (0,1)]
def analyze(c):
    w=c.w; N=c.N; F=gate_funcs(c); cache={}
    def nf(fix):
        k=tuple(sorted(fix.items()))
        if k not in cache: cache[k]=nf_fix(F,N,fix)
        return cache[k]
    NF=nf({})
    res={'NF':NF,'size':c.size()}
    # layer peel
    lay={}
    for j in range(w):
        for pre in itertools.product((0,1),repeat=j):
            base={}
            for jj,b in enumerate(pre):
                for i in range(3): base[i*w+jj]=b
            nb=nf(base)
            for q in PATS:
                fx=dict(base)
                for i in range(3): fx[i*w+j]=q[i]
                lay[(j,pre,q)]=nb-nf(fx)
    res['lay']=lay
    key={}
    for i in range(3):
        for v in (0,1):
            fx={i*w+jj:v for jj in range(w)}
            key[(i,v)]=NF-nf(fx)
    res['key']=key
    return res
if __name__=='__main__':
    out=open(D+'analysis.jsonl','w')
    for l in open(D+'pool.jsonl'):
        d=json.loads(l); c=Circ(d['w'],d['gates'],d['outs'],d['mask'])
        r=analyze(c)
        rec={'w':c.w,'mask':c.mask,'src':d['src'],'NF':r['NF'],'lay':{f'{j}|{"".join(map(str,pre))}|{"".join(map(str,q))}':v for (j,pre,q),v in r['lay'].items()},'key':{f'{i}{v}':k for (i,v),k in r['key'].items()}}
        out.write(json.dumps(rec)+'\n')
