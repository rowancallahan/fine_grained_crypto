import sys, json, time
sys.path.insert(0, '../machine')
from circ import Circ
from resynth import resynth
W = int(sys.argv[1]); mins = float(sys.argv[2]); K = int(sys.argv[3]); mi = int(sys.argv[4])
NK = int(sys.argv[5]) if len(sys.argv) > 5 else 3
c = Circ.from_json(json.load(open(f'../machine/circuits/sort_{NK}_{W}.json')))
print('start', c.size, flush=True)
d = resynth(c, 'sort', NK, W, K=K, maxin=mi, timeout=60, tries=10**9, seed=W,
            log=lambda s: print(s, flush=True), deadline=time.time() + 60 * mins)
print('final', d.size, flush=True)
json.dump(d.to_json('sort', NK, W), open(f'rs_{NK}_{W}.json', 'w'))
