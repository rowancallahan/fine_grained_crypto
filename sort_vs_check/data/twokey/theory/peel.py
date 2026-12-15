"""Peel analysis: per-layer kills of the successive peel Z(0,0), Z(1,0), ... of a two-key circuit, plus reader statistics per layer.
Layer j top variables x_j=a_j (var j), y_j=b_j (var w+j).  F_j = F restricted to layers < j set to 0 (kept as full-cube tables, independent of those vars)."""
import sys, os, numpy as np, json, random
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); sys.path.insert(0, HERE)
import tk, kf

def rowsets(w):
    V = 2 * w; R = 1 << V; r = np.arange(R)
    bit = lambda v: (r >> (V - 1 - v)) & 1
    return V, R, bit

def zero_idx(w, layers):
    """index map: row -> row with vars of the given layers cleared"""
    V, R, bit = rowsets(w); r = np.arange(R); m = 0
    for j in layers: m |= (1 << (V - 1 - j)) | (1 << (V - 1 - (w + j)))
    return r & ~m

def classes(tabs, trivs):
    return {kf.norm(t) for t in tabs} - trivs

def peel(c, cols=None):
    w = c['w']; V, R, bit = rowsets(w); cols = cols or kf.evaluate(c)
    G = cols[V:]; out = []
    for j in range(w):
        zi = zero_idx(w, range(j))
        Fj = [g[zi] for g in G]
        triv = {kf.norm(np.zeros(R, dtype=np.uint8))} | {kf.norm(((np.arange(R) >> (V - 1 - v)) & 1).astype(np.uint8) if True else None) for v in range(V) if True}
        # variables fixed in layers < j are now constant -> their normed table is the zero table, already in triv; literals of free vars are kept in triv above
        Nj = len(classes(Fj, triv))
        out.append({'N': Nj, 'F': Fj, 'triv': triv})
    ks = [out[j]['N'] - out[j + 1]['N'] for j in range(w - 1)]
    # reader statistics at each layer j < w-1 (peeled layers)
    stats = []
    for j in range(w - 1):
        Fj = out[j]['F']; triv = out[j]['triv']; mem = classes(Fj, triv)
        lit = triv
        x = ((np.arange(R) >> (V - 1 - j)) & 1).astype(np.uint8); y = ((np.arange(R) >> (V - 1 - (w + j))) & 1).astype(np.uint8)
        A = kf.norm(x & y); O = kf.norm(x | y)
        def reader(t, v):
            sh = V - 1 - v; idx = np.arange(R)
            f0 = t[idx & ~(1 << sh)]; f1 = t[idx | (1 << sh)]
            if np.array_equal(f0, f1): return False
            nz = [f for f in (f0, f1) if kf.norm(f) not in {kf.norm(np.zeros(R, dtype=np.uint8))}]
            if not nz: return True     # function of v only or constant
            if len(nz) == 2 and kf.norm(nz[0]) != kf.norm(nz[1]): return False
            return kf.norm(nz[0]) in mem or kf.norm(nz[0]) in lit
        Rs = set()
        for t in Fj:
            n = kf.norm(t)
            if n in triv: continue
            if reader(t, j) or reader(t, w + j): Rs.add(n)
        Rs2 = Rs | ({A, O} & mem)
        # classify deaths of Z(j,0) on F_j
        zj = zero_idx(w, [j]); first = {}; seen_img = set(); dc = {'const': 0, 'lit': 0, 'merge': 0}; extra = {'const': 0, 'lit': 0, 'merge': 0}
        zero = kf.norm(np.zeros(R, dtype=np.uint8)); triv_after = out[j + 1]['triv']
        order = []
        for t in Fj:
            n = kf.norm(t)
            if n in triv or n in first: continue
            first[n] = t; order.append(n)
        imgs_seen = set()
        for n in order:
            im = kf.norm(first[n][zj])
            if im == zero: kind = 'const'
            elif im in triv_after: kind = 'lit'
            elif im in imgs_seen: kind = 'merge'
            else: kind = None
            if kind:
                dc[kind] += 1
                if n not in Rs2: extra[kind] += 1
            imgs_seen.add(im)
        stats.append({'readers': len(Rs), 'R+AO': len(Rs2), 'A_in': A in mem, 'O_in': O in mem, 'deaths': dc, 'extra': extra})
    return {'N': [o['N'] for o in out], 'kills': ks, 'stats': stats}

if __name__ == '__main__':
    for w in (3, 4, 5):
        for nm, c in (('xor', tk.ripple(w, 0)), ('mux', tk.ripple(w, 1)), ('prefix', tk.prefix_sorter(w))):
            r = peel(c); print(w, nm, 'N', r['N'], 'kills', r['kills'], 'R+AO', [s['R+AO'] for s in r['stats']])
