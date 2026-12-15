import json, collections, sys
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
recs=[json.loads(l) for l in open(D+'analysis.jsonl')]
def groups(filt):
    g=collections.defaultdict(list)
    for r in recs:
        if filt(r): g[r['w']].append(r)
    return g
def tabs(title,filt):
    print('=====',title)
    for w,rs in sorted(groups(filt).items()):
        m=min(r['NF'] for r in rs)
        print(f'--- w={w}: {len(rs)} circuits, NF min {m} max {max(r["NF"] for r in rs)}; targets 10w-2={10*w-2} 10w-4={10*w-4} 5w-1={5*w-1}')
        for j in range(w):
            def L(r,pre,q): return r['lay'][f'{j}|{pre}|{q}']
            pres=[''.join(map(str,p)) for p in __import__('itertools').product((0,1),repeat=j)]
            z=''.join('0' for _ in range(j))
            k0=min(L(r,z,'000') for r in rs); k1=min(L(r,z,'111') for r in rs)
            kmx=min(max(L(r,z,'000'),L(r,z,'111')) for r in rs)
            kall=min(max(L(r,p,q) for p in pres for q in('000','111')) for r in rs)
            kall8=min(max(L(r,p,q) for p in pres for q in ['%d%d%d'%(a,b,c) for a in(0,1) for b in(0,1) for c in(0,1)]) for r in rs)
            print(f' layer {j}: min kill000={k0} min kill111={k1} min max(000,111)={kmx} | over all tied prefixes: min max={kall} (any of 8 patterns: {kall8})')
        K=lambda r,i,v: r['key'][f'{i}{v}']
        print(' key removal: min kill per (i,v):',{f'{i}{v}':min(K(r,i,v) for r in rs) for i in range(3) for v in (0,1)})
        print('   min over circuits of max_v kill (key i):',[min(max(K(r,i,0),K(r,i,1)) for r in rs) for i in range(3)],' adaptive best over i,v:',min(max(K(r,i,v) for i in range(3) for v in (0,1)) for r in rs),' max kill seen:',max(max(r['key'].values()) for r in rs))
        # at minimal-size circuits
        mr=[r for r in rs if r['NF']==m]
        print(f'  minimal-NF circuits ({len(mr)}): key min-adaptive',min(max(r['key'].values()) for r in mr),'layer0 min max(000,111)',min(max(r['lay']['0||000'],r['lay']['0||111']) for r in mr), 'min k000',min(r['lay']['0||000'] for r in mr),'min k111',min(r['lay']['0||111'] for r in mr))
tabs('PLAIN (mask 0) circuits',lambda r:r['mask']==0)
tabs('RAW TWISTED (mask!=0) circuits (raw 000/111 on twisted)',lambda r:r['mask']!=0)
