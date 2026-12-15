import json,glob,sys
CATS=['D1','D2','D3','D4','D5','rc','ra','rm']
def load(n,w):
    cs=[]
    for f in sorted(glob.glob(f'out/cell_{n}_{w}*.json')): cs+=json.load(open(f))['circuits']
    return cs
for n,w in [(4,2),(4,3),(5,3),(8,3)]:
    cs=load(n,w); thr=[5]*(w-1)+[4]
    print(f'=== cell ({n},{w}): {len(cs)} circuits, {sum(len(c["keys"]) for c in cs)} (circuit,key) pairs; thresholds {thr}, sum target {5*w-1}')
    for j in range(w):
        best=None
        for c in cs:
            for r in c['keys']:
                if best is None or r['kills'][j]<best[0]: best=(r['kills'][j],c['name'],r['key'],r['cats'][j])
        print(f'  min kill at j={j}: {best[0]} ({best[1]}, key {best[2]}) cats {dict((k,v) for k,v in best[3].items() if v)}')
        # min of each category at j over everything
    # min per category per j
    for j in range(w):
        print(f'  j={j} min per category over all:',{k:min(r['cats'][j][k] for c in cs for r in c['keys']) for k in CATS})
    sm=min((sum(r['kills']),c['name'],r['key']) for c in cs for r in c['keys'])
    viol=[(c['name'],r['key'],r['kills']) for c in cs for r in c['keys'] if any(r['kills'][j]<thr[j] for j in range(w))]
    print('  min total over (circuit,key):',sm,'target',5*w-1,'; violations of thresholds:',len(viol),viol[:3])
    # worst key per circuit / best key
    worst=[min(min(r['kills']) for r in c['keys']) for c in cs]
    bestkey_ok=sum(any(all(r['kills'][j]>=thr[j] for j in range(w)) for r in c['keys']) for c in cs)
    print('  circuits where best key satisfies thresholds:',bestkey_ok,'/',len(cs),'; min over circuits of worst-key min kill:',min(worst))
    # also 'pure' c(j): min over all of kill at j, in sum
    print('  c(j) data:',[min(r['kills'][j] for c in cs for r in c['keys']) for j in range(w)])
    # who attains minimal at each j: list circuits with min kills at j
    for j in range(w):
        m=min(r['kills'][j] for c in cs for r in c['keys'])
        who=sorted({c['name'] for c in cs for r in c['keys'] if r['kills'][j]==m})
        print(f'  j={j} min {m} attained by',who[:8])
