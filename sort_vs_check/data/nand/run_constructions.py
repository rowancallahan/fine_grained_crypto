import sys, json, time; sys.path.insert(0, '.')
from keystep_lib import *
rows = []
for n in (4, 5):
    for w in (1, 2, 3, 4):
        if n * w > 16: continue
        tg = targets(n, w)
        for name, net in NETS[n].items():
            g, o = sorter_net(n, w, net)
            ok, M0, dr = report(n, w, g, o, tg)
            L = live(n * w, g, o)
            rows.append(dict(src='net-' + name, n=n, w=w, ok=ok, gates=len(g), M=M0, maxdrop=max(dr.values()), mindrop=min(dr.values()), g6w=6*w, g5w1=5*w-1))
            print(rows[-1], flush=True)
        for w2 in [w]:
            for f in [f'sort_{n}_{w}.json']:
                try: d = json.load(open('../machine/circuits/' + f))
                except Exception: continue
                g, o = b2_to_nand(d)
                ok, M0, dr = report(n, w, g, o, tg)
                rows.append(dict(src='b2map', n=n, w=w, ok=ok, gates=len(g), M=M0, maxdrop=max(dr.values()), mindrop=min(dr.values()), g6w=6*w, g5w1=5*w-1))
                print(rows[-1], flush=True)
json.dump(rows, open('keystep_adv/constructions_out.json', 'w'), indent=1)
