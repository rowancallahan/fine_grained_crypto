"""Where do m_1 / M_1 (second output bits, functions of (x,y,a1,b1) only) die or read tops?  top layer, Z(0,0)."""
import sys, os, random, json, glob, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np, tk, kf, peel
import ls_peel_helpers as H
from adv_top import to_tk
def from_genome(w, ops, A, B):
    return {'n': 2, 'w': w, 'gates': [(((o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1), a, b) for o, a, b in zip(ops, A, B)], 'outputs': None}
def analyse(c):
    w = c['w']; V = 2 * w; R = 1 << V; cols = kf.evaluate(c); r = np.arange(R)
    bit = lambda v: ((r >> (V - 1 - v)) & 1)
    a = sum(bit(i) << (w - 1 - i) for i in range(w)); b = sum(bit(w + i) << (w - 1 - i) for i in range(w))
    mn, mx = np.minimum(a, b), np.maximum(a, b)
    tg = {'m1': kf.norm(((mn >> (w - 2)) & 1).astype(np.uint8)), 'M1': kf.norm(((mx >> (w - 2)) & 1).astype(np.uint8))}
    zi = peel.zero_idx(w, [0]); triv0 = kf.trivset(cols[:V]); zero = kf.norm(np.zeros(R, dtype=np.uint8))
    lit = {kf.norm(bit(v)[zi].astype(np.uint8)) for v in range(V)} | {zero}
    seen = {}; seen_img = {}; D = {}; first = {}
    for gi, (op, ia, ib) in enumerate(c['gates']):
        n = kf.norm(cols[V + gi])
        if n in triv0 or n in first: continue
        first[n] = (gi, ia, ib); im = kf.norm(cols[V + gi][zi])
        D[n] = 'triv' if im in lit else ('merge' if im in seen_img else None); seen_img.setdefault(im, n)
    x = cols[0]; y = cols[w]; AO = {kf.norm(x & y), kf.norm(x | y)}
    out = {}
    for k, t in tg.items():
        if t not in first: out[k] = 'absent'; continue
        gi, ia, ib = first[t]; rd = ia in (0, w) or ib in (0, w)
        out[k] = ('R' if rd else '') + ('D:' + str(D[t]) if D[t] else 'survives')
    # is a1&b1 / a1|b1 a member before?
    ab = kf.norm((bit(1) & bit(w + 1)).astype(np.uint8)); ob = kf.norm((bit(1) | bit(w + 1)).astype(np.uint8))
    out['a1&b1 member'] = ab in first; out['a1|b1 member'] = ob in first
    return out
fams = []
for w in (3, 4):
    for nm, c in (('x', tk.ripple(w, 0)), ('m', tk.ripple(w, 1)), ('p', tk.prefix_sorter(w))):
        fams.append((nm + str(w), c))
        for sd in range(3): fams.append(('mask' + nm + str(w), H.mask_every_layer(c, w, random.Random(sd))))
for f in glob.glob('hunts3/*.json'):
    try: d = json.load(open(f))
    except Exception: continue
    if 'ops' in d: fams.append(('ann3', from_genome(3, d['ops'], d['A'], d['B'])))
cnt = collections.Counter()
for lab, c in fams:
    o = analyse(c); cnt[(o['m1'], o['M1'], o['a1&b1 member'], o['a1|b1 member'])] += 1
for k, v in sorted(cnt.items(), key=str): print(k, v)
