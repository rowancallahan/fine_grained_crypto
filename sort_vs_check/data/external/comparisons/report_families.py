import json, statistics
d=json.load(open('families.json'))
for w in (2,3):
  for nand in (False,True):
    R=[r for r in d if r['w']==w and r['nand']==nand]
    if not R: continue
    T=R[0]['target']
    print('w',w,'NAND' if nand else 'B2',len(R),'circuits; target 8w-4=',T,'size min/med',min(r['size'] for r in R),statistics.median(r['size'] for r in R))
    for key in ('fix','D','near'):
        v=[x for r in R for x in r['g_'+key]]; print('  g',key,'min/med/max',min(v),statistics.median(v),max(v))
    for sz in ('1','2','3','4'):
        v=[r['best'][sz][0] for r in R]; print('  best Bonf size',sz,'min/med/max',min(v),statistics.median(v),max(v),' #circuits >target',sum(x>T for x in v))
    print('  bonf_all max',max(r['bonf_all'] for r in R),'union_all/size avg',round(statistics.mean(r['union_all']/r['size'] for r in R),2))
    print('  ovfrac avg',{k:round(statistics.mean(r['ovfrac'][k] for r in R if r['ovfrac'][k] is not None),2) for k in R[0]['ovfrac']})
    # which circuits fail to exceed target at size 2,3
    for sz in ('2','3'):
        bad=[r for r in R if r['best'][sz][0]<=T]; print('  size',sz,'#circuits with best<=target:',len(bad))
    r0=min(R,key=lambda r:r['size']); print('  smallest circuit',r0['name'],r0['size'],'best',{k:(v[0],v[1]) for k,v in r0['best'].items() if k in ('2','3')}, 'g_fix',r0['g_fix'],'g_D',r0['g_D'],'g_near',r0['g_near'])
