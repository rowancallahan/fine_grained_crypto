import json, glob, collections
best = {}
tab = collections.defaultdict(lambda: collections.defaultdict(lambda: 99))
rows = []
for p in glob.glob('res_w*.jsonl'):
    for l in open(p):
        r = json.loads(l[7:]) if l.startswith('RESULT') else json.loads(l)
        if r['missing']: continue
        rows.append(r); tab[r['w']][r['s']] = min(tab[r['w']][r['s']], r['maxk'])
        k = r['w']
        if k not in best or (r['maxk'], r['cntmax']) < (best[k]['maxk'], best[k]['cntmax']): best[k] = r
print('runs', len(rows))
for w in sorted(tab): print('w', w, 'min maxk by s:', dict(sorted(tab[w].items())))
for w, r in best.items(): print('BEST w', w, 'maxk', r['maxk'], 'x', r['cntmax'], 's', r['s'], 'N0', r['N0'], r['maxitems'])
json.dump({str(w): r for w, r in best.items()}, open('best_witness.json', 'w'))
