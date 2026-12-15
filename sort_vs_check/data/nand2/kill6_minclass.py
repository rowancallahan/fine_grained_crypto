import sys, collections, json
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_analyze import *
def extras_class(c):
    s=structure(c); i=s['info']; N=c.N; w=c.w; v=c.tts(); g=i['g']
    T,Rd,Rr,C,D=s['T'],s['Rd'],s['Readers'],s['ConsT'],s['D']
    can=T|Rd|({g} if g is not None else set())
    rem,rows=restr_rows(N,{0:0,w:0})
    res=lambda f: restrict(f,rows)
    out=[]
    for f in sorted(D-can):
        k=i['first'][f]-N; a,b=c.gates[k]; fa,fb=v[a],v[b]
        if f in Rr: out.append('reader')
        elif f in C: out.append('T-consumer')
        elif fa in D or fb in D or fa in T or fb in T:
            out.append('reads dead fn (other)')
        elif res(fa)==(~res(fb))&((1<<len(rows))-1): out.append('complementary pair')
        else: out.append('OTHER')
    return sorted(out), len(s['M'])
if __name__=='__main__':
    rs=[r for r in load() if r['mask']==0]
    for w in (2,3,4,5):
        g=[r for r in rs if r['w']==w]
        ks=[(classify(r['c'],0)['kill'],r) for r in g]; m=min(k for k,_ in ks)
        C=collections.Counter()
        for k,r in ks:
            if k==m: C[(tuple(extras_class(r['c'])[0]),extras_class(r['c'])[1])]+=1
        print('w',w,'min kill',m,'circuits',sum(C.values()),dict(C))
    # all plain w=2 by kill value: composition of non-canonical extras
    C=collections.Counter()
    for r in rs:
        if r['w']==2:
            e,mg=extras_class(r['c']); C[tuple(sorted(set(e)))]+=1
    print('w=2 all plain circuits: set of extra-class kinds',dict(C))
