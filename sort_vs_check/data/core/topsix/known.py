import json, sys
sys.path.insert(0, '/'.join(__file__.split('/')[:-1]))
from ev import *
base = __file__.rsplit('/core/', 1)[0]
for fn in ['experiments/sort2_msb.json', 'experiments/sort2_lsb.json']:
    d = json.load(open(f'{base}/{fn}'))
    for m, c in sorted(d.items(), key=lambda x: int(x[0])):
        m = int(m)
        if m > 6: continue
        gates = [tuple(g) for g in c['gates']]
        nin = 2*m
        ok = is_sorter(nin, gates, m)
        if not ok:
            print(fn, m, 'NOT a sorter (check tt convention)'); continue
        N0, k = report(nin, gates, m)
        print(fn, 'm=%d gates=%d N=%d kills(tie0,tie1)=%s  4m ok=%s step4 ok=%s' % (m, len(gates), N0, k, N0 >= 4*m, max(k) >= 4))
