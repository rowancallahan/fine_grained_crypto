"""Analyse PARTIAL masked families dumped by lmadv.dump_partial (at the moment the builder fails).
For each item type Z(j,c): kill breakdown (reader / other-trivial / collision), which items are at the cap, stage of failure.
usage: python3 partial_analysis.py [files]"""
import sys, os, json, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf, lm
from classify import analyse as _unused

def analyse_partial(d):
    n, wp = d['n'], d['w']; V = n * wp
    c = {'n': n, 'w': wp, 'gates': [(tuple(g[0]), g[1], g[2]) for g in d['gates']], 'outputs': []}
    cols = kf.evaluate(c); G = np.stack(cols[V:])
    norm = lm._norm_rows(G)
    triv0 = {np.packbits(np.zeros(G.shape[1], np.uint8)).tobytes()} | {r.tobytes() for r in lm._norm_rows(np.stack(cols[:V]))}
    keys = []; cls = {}
    for t, r in enumerate(norm):
        k = r.tobytes()
        if k in triv0: continue
        if k not in cls: cls[k] = []; keys.append(k)
        cls[k].append(t)
    N = len(keys)
    R = [set() for _ in range(wp)]
    for ci, k in enumerate(keys):
        for t in cls[k]:
            for x in c['gates'][t][1:]:
                if 0 <= x < V: R[x % wp].add(ci)
    ctx = lm.Ctx(n, wp); out = {}
    for it, (idx, trv) in zip(ctx.items, ctx.pre):
        if it['type'] != 'Z': continue
        j = it['j']; img = {}
        for ci, k in enumerate(keys):
            row = lm._norm_rows(G[cls[k][0]:cls[k][0] + 1][:, idx])[0].tobytes(); img.setdefault(row, []).append(ci)
        rd = ot = co = 0
        for row, cl in img.items():
            if row in trv:
                for ci in cl:
                    if ci in R[j]: rd += 1
                    else: ot += 1
            else: co += len(cl) - 1
        out[it['name']] = dict(kill=rd + ot + co, reader=rd, other_triv=ot, coll=co, nR=len(R[j]))
    return N, out

if __name__ == '__main__':
    files = sys.argv[1:] or sorted(glob.glob(os.path.join(HERE, 'partial', '*cap16*.json')) + glob.glob(os.path.join(HERE, 'partial', '*cap64*.json')))
    for f in files:
        d = json.load(open(f)); N, out = analyse_partial(d)
        print(os.path.basename(f), 'N(circuit)=', N, 'N(builder)=', d['N'], 'stage:', d['stage'], 'builder-loss max', max(d['loss']))
        for nm, v in out.items(): print('   %-6s' % nm, v)
