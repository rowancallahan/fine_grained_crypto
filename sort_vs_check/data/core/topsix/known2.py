import json, sys, glob
sys.path.insert(0, '/'.join(__file__.split('/')[:-1]))
from ev import *
base = __file__.rsplit('/core/', 1)[0]
for fn in sorted(glob.glob(f'{base}/twokey/newupper/circ_2_*.json')):
    c = json.load(open(fn)); m = c['w']
    if m > 6: continue
    gates = [(a, b, tt) for tt, a, b in c['gates']]
    ok = is_sorter(2*m, gates, m)
    if not ok: print(fn, 'not sorter'); continue
    N0, k = report(2*m, gates, m)
    print(fn.split('/')[-1], 'm=%d gates=%d N=%d kills=%s' % (m, len(gates), N0, k))
