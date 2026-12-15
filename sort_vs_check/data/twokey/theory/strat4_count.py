"""strat4: count distinct cofactor images.  For top layer (x=a0,y=b0), c in {0,1}: members = non-trivial classes of F;
image_c(f) = f|_{x=y=c}, trivial if const/literal(of surviving var).  N_c = # distinct non-trivial image classes.
kill(c) = N - N_c.  Report N, |K|, N0, N1, kills, #members dying on both / one side, image-set overlap I0&I1, etc."""
import sys, os, glob, json, random, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..'))
import numpy as np, tk, kf, peel
import ls_peel_helpers as HH

def from_genome(w, ops, A, B):
    return {'n': 2, 'w': w, 'gates': [(((o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1), a, b) for o, a, b in zip(ops, A, B)], 'outputs': None}

def analyse(c):
    w = c['w']; V = 2 * w; R = 1 << V; cols = kf.evaluate(c); r = np.arange(R)
    bit = lambda v: ((r >> (V - 1 - v)) & 1)
    triv = kf.trivset(cols[:V])
    mem = {}
    for t in cols[V:]:
        n = kf.norm(t)
        if n not in triv and n not in mem: mem[n] = t
    N = len(mem)
    x = cols[0]; y = cols[w]
    K = {kf.norm(x & y), kf.norm(x | y)} & set(mem)
    # readers of top literal
    out = {'N': N, 'AO': len(K)}
    ims = {}
    for cc in (0, 1):
        zi = peel.zero_idx(w, [0]) if cc == 0 else (r | (1 << (V - 1)) | (1 << (V - 1 - w)))
        trv = {kf.norm(np.zeros(R, dtype=np.uint8))} | {kf.norm(bit(v)[zi].astype(np.uint8)) for v in range(V)}
        seen = {}; st = {}
        for n, t in mem.items():
            im = kf.norm(t[zi])
            if im in trv: st[n] = 'T'
            elif im in seen: st[n] = 'M'
            else: st[n] = 'N'; seen[im] = n
            ims[(cc, n)] = im
        out['N%d' % cc] = len(seen); out['k%d' % cc] = N - len(seen); out['st%d' % cc] = st; out['seen%d' % cc] = set(seen)
    # joint
    both = sum(1 for n in mem if out['st0'][n] != 'N' and out['st1'][n] != 'N')
    new_both = sum(1 for n in mem if out['st0'][n] == 'N' and out['st1'][n] == 'N')
    # images are functions on same cube (full table, independent of x,y); compare I0, I1 as sets of classes
    I0 = {ims[(0, n)] for n in mem if out['st0'][n] == 'N'}; I1 = {ims[(1, n)] for n in mem if out['st1'][n] == 'N'}
    out.update(both_dead=both, new_both=new_both, ov=len(I0 & I1), U=len(I0 | I1))
    # pair injectivity: members distinct as pairs of images?
    pairs = collections.Counter((ims[(0, n)], ims[(1, n)]) for n in mem)
    out['pair_dups'] = sum(v - 1 for v in pairs.values())
    return out

def fams():
    for w in (2, 3, 4, 5):
        for nm, c in (('xor', tk.ripple(w, 0)), ('mux', tk.ripple(w, 1)), ('pre', tk.prefix_sorter(w))):
            yield nm + str(w), c
            if w <= 4:
                for sd in range(2): yield 'mask' + nm + str(w), HH.mask_every_layer(c, w, random.Random(sd))
    for d, w in (('hunts3', 3), ('hunts4', None), ('hunts5', None)):
        for f in sorted(glob.glob(os.path.join(H, d, '*.json'))):
            try: j = json.load(open(f))
            except Exception: continue
            if 'ops' not in j: continue
            ww = j.get('w') or {19: 3}.get(j.get('s')) or 3
            if d == 'hunts3': ww = 3
            try: yield d + ':' + os.path.basename(f)[:30], from_genome(ww, j['ops'], j['A'], j['B'])
            except Exception: pass
    for f in sorted(glob.glob(os.path.join(H, 'hunts2', '*.json'))):
        try: j = json.load(open(f))
        except Exception: continue
        if 'circuit' in j and isinstance(j['circuit'], dict):
            cc = j['circuit']; yield 'h2:' + os.path.basename(f)[:28], {'n': 2, 'w': cc['w'], 'gates': [(tuple(op), a, b) for a, b, op in cc['gates']], 'outputs': cc['outputs']}

if __name__ == '__main__':
    print('%-34s %3s %2s | %3s %3s | k0 k1 k0+k1 2K slack | both_dead new_both ov U pairdup' % ('fam', 'N', 'K', 'N0', 'N1'))
    for lab, c in fams():
        try:
            if c['w'] > 5: continue
            o = analyse(c)
        except Exception as e:
            print(lab, 'ERR', e); continue
        print('%-34s %3d %2d | %3d %3d | %2d %2d %3d %3d %3d | %3d %3d %3d %3d %3d' % (lab, o['N'], o['AO'], o['N0'], o['N1'], o['k0'], o['k1'], o['k0'] + o['k1'], 2 * o['AO'], o['k0'] + o['k1'] - 2 * o['AO'], o['both_dead'], o['new_both'], o['ov'], o['U'], o['pair_dups']))
