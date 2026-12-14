"""Collision pairs under Z(j,c): classify (A,rep) with equal nontrivial image by the XOR-difference D = A xor rep (up to complement):
  'pure'   : D depends only on layer-j variables   (A = rep + f(layer j): 'mask adjacent', touch-lemma generalisation)
  'zeroset': D vanishes on {layer j = c} but is not pure
  and if the colliding class is a reader (direct) of layer j.   usage: python3 collisions.py files"""
import sys, os, json, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf, lm

def depends_only(tab, V, keep):
    T = tab.reshape((2,) * V)
    for v in range(V):
        if v in keep: continue
        if not np.array_equal(np.take(T, 0, axis=v), np.take(T, 1, axis=v)): return False
    return True

def run(c, quiet=False):
    n, wp = c['n'], c['w']; V = n * wp; cols = kf.evaluate(c); G = np.stack(cols[V:])
    norm = lm._norm_rows(G)
    triv0 = {np.packbits(np.zeros(G.shape[1], np.uint8)).tobytes()} | {r.tobytes() for r in lm._norm_rows(np.stack(cols[:V]))}
    keys = []; cls = {}
    for t, r in enumerate(norm):
        k = r.tobytes()
        if k in triv0: continue
        if k not in cls: cls[k] = []; keys.append(k)
        cls[k].append(t)
    ctx = lm.Ctx(n, wp); tot = {}
    for it, (idx, trv) in zip(ctx.items, ctx.pre):
        if it['type'] != 'Z' or it['name'][-1] != '0': continue
        j = it['j']; layer = {i * wp + j for i in range(n)}; img = {}
        for ci, k in enumerate(keys):
            row = lm._norm_rows(G[cls[k][0]:cls[k][0] + 1][:, idx])[0].tobytes(); img.setdefault(row, []).append(ci)
        cnt = dict(pure=0, zeroset=0, trivpure=0, trivother=0)
        for row, cl in img.items():
            if row in trv:
                continue
            if len(cl) > 1:
                rep = cl[0]
                for ci in cl[1:]:
                    D = G[cls[keys[ci]][0]] ^ G[cls[keys[rep]][0]]
                    cnt['pure' if depends_only(D, V, layer) else 'zeroset'] += 1
        tot[it['name']] = cnt
    return tot

if __name__ == '__main__':
    for f in sys.argv[1:]:
        d = json.load(open(f))
        if 'outputs' in d and not d['outputs']: d = dict(d, outputs=[])
        print(os.path.basename(f), run({'n': d['n'], 'w': d['w'], 'gates': [(tuple(g[0]), g[1], g[2]) for g in d['gates']], 'outputs': d['outputs']}))
