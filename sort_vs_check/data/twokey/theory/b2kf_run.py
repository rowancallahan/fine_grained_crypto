import sys, glob, json; sys.path.insert(0, '.')
from b2kf_lib import *
R = '../../'
cells = [(3,2),(4,2),(3,3),(4,3),(3,4)]
rows = []
for n, w in cells:
    cs = []
    for p in sorted(glob.glob(R + f'machine/circuits/sort_{n}_{w}.json') + glob.glob(R + f'twokey/newupper/circ_{n}_{w}_*.json')):
        cs.append((p.split('/')[-1], load(p)))
    cs.append(('ripple-net', net_circuit(n, w, NETS[n])))
    # two-key comparator from stored 2-key sorter (7w-4 for w>=3)
    for p in sorted(glob.glob(R + f'twokey/newupper/circ_2_{w}_*.json')):
        c2 = load(p)
        def cmpf(B, A, Bw, c2=c2):
            m = {}
            for i in range(w): m[i] = A[i]; m[w + i] = Bw[i]
            for gi, (a, b, tt) in enumerate(c2['gates']): m[2 * w + gi] = B.g(m[a], m[b], tt)
            o = c2['outputs']; return [m[x] for x in o[:w]], [m[x] for x in o[w:]]
        cs.append(('net-cmp' + str(len(c2['gates'])), net_circuit(n, w, NETS[n], cmpf)))
    for name, C in cs:
        if not is_sorter(C): print('NOT SORTER', n, w, name); continue
        pr = profile(C); sz = size(C)
        print(n, w, name, 'size', sz, 'maxkill', max(pr.values()), 'minkill', min(pr.values()), 'per-key(c0,c1)', [(pr[(k,0)], pr[(k,1)]) for k in range(n)], '4w+1=', 4*w+1, '4w-1=', 4*w-1, flush=True)
