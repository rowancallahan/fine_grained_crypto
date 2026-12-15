import json
from collections import defaultdict
d = json.load(open('census.json'))
g = defaultdict(list)
for x in d: g[(x['n'], x['w'])].append(x)
o = []
for (n, w), L in sorted(g.items(), key=lambda t: (t[0][1], t[0][0])):
    o.append(f"\n### (n,w)=({n},{w})   2w-1={2*w-1}, 4w-2={4*w-2}, 4w-3={4*w-3}\n")
    o.append("| family | N | maxkill | minkill | min/max \\|D\\| | \\|D0∩D1\\| range over keys | \\|D0∪D1\\| range | shared: reader/out/other (sum over keys) |")
    o.append("|---|---|---|---|---|---|---|---|")
    for x in sorted(L, key=lambda x: x['file']):
        if 'thin_new' in x['file'] and 'cap30' not in x['file'] and 'cap8' not in x['file']: pass
        rs = x['rows']; ds = [r['d0'] for r in rs] + [r['d1'] for r in rs]
        cl = {t: sum(r['cls'][t] for r in rs) for t in ('reader', 'out', 'other')}
        o.append(f"| {x['file'].replace('cell33/','c33/').replace('thin_new/','tn/')} | {x['N']} | {x['maxkill']} | {x['minkill']} | {min(ds)}/{max(ds)} | {min(r['inter'] for r in rs)}-{max(r['inter'] for r in rs)} | {min(r['union'] for r in rs)}-{max(r['union'] for r in rs)} | {cl['reader']}/{cl['out']}/{cl['other']} |")
    o.append(f"\nmin over families of maxkill: {min(x['maxkill'] for x in L)}  ({[x['file'].split('/')[-1] for x in L if x['maxkill']==min(y['maxkill'] for y in L)][:3]}); "
             f"min over families,keys of |D0∪D1|: {min(x['minunion'] for x in L)}; min |D_(k,c)| anywhere: {min(min(r['d0'],r['d1']) for x in L for r in x['rows'])}; "
             f"max |D0∩D1|/min(|D0|,|D1|): {max(r['inter']/max(1,min(r['d0'],r['d1'])) for x in L for r in x['rows']):.2f}; "
             f"min of same ratio: {min(r['inter']/max(1,min(r['d0'],r['d1'])) for x in L for r in x['rows']):.2f}")
open('census_table.md', 'w').write('\n'.join(o))
print('\n'.join(o)[:200])
