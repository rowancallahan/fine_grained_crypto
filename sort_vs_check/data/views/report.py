import json,sys,glob
VIEWS=['V01','V23','V02','V13','V03','V12']
rows=[]
for f in sorted(glob.glob('results_*.json')): rows+=json.load(open(f))
for n in sorted(set(r['n'] for r in rows)):
    R=[r for r in rows if r['n']==n]
    print('\n=== n=%d  (3n-3=%d, 5n-5=%d, 6n-6=%d) ==='%(n,3*n-3,5*n-5,6*n-6))
    print('%-34s %4s %4s | %s | %s | maxPairU minPairU  min∩(01,23) U(01,23) all6'%('circuit','size','|S|','|U_V| (01,23,02,13,03,12)','N(S∘V)'))
    for r in sorted(R,key=lambda r:r['all6']):
        pu=[v[1] for v in r['pair'].values()]
        print('%-34s %4d %4d | %s | %s | %3d %3d   %3d %3d  %3d'%(r['name'][:34],r['size'],r['S'],' '.join('%3d'%r['U'][v] for v in VIEWS),' '.join('%3d'%r['N'][v] for v in VIEWS),max(pu),min(pu),r['pair']['V01|V23'][0],r['pair']['V01|V23'][1],r['all6']))
    mp=min(R,key=lambda r:max(v[1] for v in r['pair'].values())); ma=min(R,key=lambda r:r['all6'])
    print('MIN max-pair-union: %d (%s); MIN all6: %d (%s); MIN|S|: %d'%(max(v[1] for v in mp['pair'].values()),mp['name'],ma['all6'],ma['name'],min(r['S'] for r in R)))
    # pair sharing
    import itertools
    print('pair: min/max intersection over circuits, min union')
    for p in R[0]['pair']:
        print('  %s  inter min %d max %d | union min %d max %d'%(p,min(r['pair'][p][0] for r in R),max(r['pair'][p][0] for r in R),min(r['pair'][p][1] for r in R),max(r['pair'][p][1] for r in R)))
    print('N<|U| count:',sum(any(r['N'][v]<r['U'][v] for v in VIEWS) for r in R),'of',len(R),'; max gap',max(r['U'][v]-r['N'][v] for r in R for v in VIEWS))
    print('min triple union', min(min(r['triple'].values()) for r in R))
    print('min|U_V| per view',{v:min(r['U'][v] for r in R) for v in VIEWS})
