import sys, json, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_analyze import *
rs=load()
rows=[]
for r in rs:
    res=kills(r['c'],r['mask'])
    rows.append(dict(w=r['w'],mask=r['mask'],size=r['size'],NF=res['NF'],src=r['srcs'][0],gates=r['gates'],outs=r['outs'],
        kills={'%d,%d%d'%(k[0],k[1][0],k[1][1]):v for k,v in res.items() if k!='NF'}))
json.dump(rows,open('kill6_kills.json','w'))
def tab(sel,title):
    print(title)
    for w in sorted(set(r['w'] for r in rows if sel(r))):
        grp=[r for r in rows if r['w']==w and sel(r)]
        print(' w=%d: %d circuits, sizes %d..%d'%(w,len(grp),min(r['size'] for r in grp),max(r['size'] for r in grp)))
        for layer in range(w):
            line=[]
            for pair in ('00','11','01','10'):
                ks=[r['kills']['%d,%s'%(layer,pair)][0] for r in grp]; ka=[r['kills']['%d,%s'%(layer,pair)][1] for r in grp]
                line.append('%s: min %d (any-prefix min %d)'%(pair,min(ks),min(ka)))
            print('   layer',layer,' | '.join(line))
tab(lambda r:r['mask']==0,'PLAIN order')
tab(lambda r:r['mask']!=0,'XOR-masked (peel values given in raw coordinates; "main" prefix = twisted zeros; twisted-zero pair at layer j = mask bit)')
# main twisted peel for masked: pair = mask bit
print('masked, twisted-zero pair at each layer:')
for w in (1,2,3):
    grp=[r for r in rows if r['w']==w and r['mask']!=0]
    for layer in range(w):
        ks=collections.Counter(r['kills']['%d,%d%d'%(layer,(r['mask']>>(w-1-layer))&1,(r['mask']>>(w-1-layer))&1)][0] for r in grp)
        print('  w',w,'layer',layer,'min',min(ks),sorted(ks.items())[:8])
# histograms
for w in (2,3):
    for layer in range(w):
        for pair in ('00','11','01','10'):
            ks=collections.Counter(r['kills']['%d,%s'%(layer,pair)][0] for r in rows if r['w']==w and r['mask']==0)
            print('hist plain w=%d layer=%d pair=%s'%(w,layer,pair),sorted(ks.items()))
# near-minimal sizes only (w=2 size<=14)
for pair in ('00','11','01','10'):
    ks=collections.Counter(r['kills']['0,%s'%pair][0] for r in rows if r['w']==2 and r['mask']==0 and r['size']<=15)
    print('w=2 size<=15 layer0',pair,sorted(ks.items()))
