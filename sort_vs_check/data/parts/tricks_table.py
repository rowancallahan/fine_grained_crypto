import json
c = json.load(open('tricks_pairs_canon.json')); f = json.load(open('tricks_pairs.json'))
F = {r['name']: r for r in f}
print('| circuit | size | per-pair survivors A_ij (canonical) | non-adjacent pairs: gates dead in all adjacent restrictions | union adj | union all | non-adj-only (canon) | non-adj-only (all assignments) | private Σ | shared |')
print('|---|---|---|---|---|---|---|---|---|---|')
for r in c:
    if r['n'] == 2: continue
    pp = '; '.join('%s:%d' % (k, d['A']) for k, d in r['pairs'].items())
    dd = '; '.join('%s:%d' % (k, d['dead_in_adj']) for k, d in r['pairs'].items() if 'dead_in_adj' in d)
    print('| %s | %d | %s | %s | %d | %d | %d (%.0f%%) | %d | %d | %d |' % (r['name'], r['size'], pp, dd, r['Uadj'], r['Uall'], r['nonadj_only'], 100.0 * r['nonadj_only'] / r['size'], F[r['name']]['nonadj_only'], r['sum_priv'], r['shared']))
