import sys, collections
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import an4p
def kinds(r,f):
    c=r['circ']; N=c.N; M=c.M; nimg=r['nimg']; cl=r['cl']
    ks=set()
    for x in cl[f]:
        a,b=c.gates[x-N]
        if a==b: ks.add('inv')
        elif nimg[a]==M or nimg[b]==M: ks.add('c1')
        elif nimg[a]==0 or nimg[b]==0: ks.add('c0')
        else: ks.add('plain')
    return ks
def main(n,w):
    rs=an4p.run(n,w)
    tot=collections.Counter(); inst=collections.Counter()
    for r in rs:
        groups=r['groups']; 
        gk=collections.Counter()
        for g,fs in groups.items():
            if len(fs)<2: continue
            allk=[frozenset(kinds(r,f)) for f in fs]
            hasc1=any('c1' in k for k in allk); hasinv=any('inv' in k for k in allk)
            # c1 consumer class count
            nc1=sum(1 for k in allk if 'c1' in k)
            tot[('groupsize',len(fs))]+=1
            tot[('hasc1',hasc1,'hasinv',hasinv)]+=len(fs)-1
            gk[hasc1]+=len(fs)-1
        inst[(gk[True]>0, r['merge']>0)]+=1
    print(n,w,'instances',len(rs))
    for k,v in sorted(tot.items(),key=str): print('  ',k,v)
    print('  inst (has c1-merge, has merge)',dict(inst))
    # instances with merge but no c1 consumer
    bad=[r for r in rs if r['merge']>0 and not any(any('c1' in kinds(r,f) for f in fs) for fs in r['groups'].values() if len(fs)>1)]
    print('  merge but no c1 consumer:',len(bad))
for a in [(4,1),(4,2),(4,3),(5,2),(5,3)]: main(*a)
