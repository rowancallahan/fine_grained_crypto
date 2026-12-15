import json, glob, collections
keys = ['rl','r_dNO','r_dF','r_dAll','n_drop','n_nonaff','n_dropF','sch','r_span','r_hor','r_col','tot_rank']
for cell in ['3_2','3_3','4_2','w1']:
    R = json.load(open('lemmak_deg_out/%s.json'%cell))
    print('== cell', cell, len(R), 'families')
    groups = collections.defaultdict(list)
    for r in R: groups[(r['n'], r['w'])].append(r)
    for (n, w), fs in sorted(groups.items()):
        print(' (n,w)=(%d,%d) families=%d  4w=%d' % (n, w, len(fs), 4*w))
        # per-family best fixing: max over fixings of key; report min over families (worst family) and max
        for key in keys:
            best = [max(x[key] for x in f['rows']) for f in fs]
            print('   max_fix %-9s  min_fam=%3d  med=%3d  max_fam=%3d' % (key, min(best), sorted(best)[len(best)//2], max(best)))
        # relations pointwise per fixing
        for key in keys[1:]:
            ge = sum(1 for f in fs for x in f['rows'] if x[key] >= x['rl']); le = sum(1 for f in fs for x in f['rows'] if x[key] <= x['rl']); tot = sum(len(f['rows']) for f in fs)
            print('   pointwise %-9s >=rl: %d/%d   <=rl: %d/%d' % (key, ge, tot, le, tot))
        nd = collections.Counter(tuple(sorted(collections.Counter(f['degF']).items())) for f in fs)
        print('   output-degree histograms (deg:count) over families:', [(dict(k), v) for k, v in nd.most_common(4)])
        print('   max deg NO min/max: %d/%d ; NO deg>=3 count min/max %d/%d'%(min(f['maxdegNO'] for f in fs),max(f['maxdegNO'] for f in fs),min(f['nNOdeg_ge3'] for f in fs),max(f['nNOdeg_ge3'] for f in fs)))
