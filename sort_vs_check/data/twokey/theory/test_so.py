"""Sub-lemmas SL1/SL2 (second-order death): under Z(0,0), a member g outside R u {A,O} having an input wire whose image is CONSTANT dies.
Checks every gate of every family (top layer, c=0 and c=1 by complementing the constant)."""
import sys, os, random, json, glob, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np, tk, kf, peel
import ls_peel_helpers as H
from adv_top import to_tk
def from_genome(w, ops, A, B):
    return {'n': 2, 'w': w, 'gates': [(((o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1), a, b) for o, a, b in zip(ops, A, B)], 'outputs': None}
stat = collections.Counter()
def check(c, cc):
    w = c['w']; V = 2 * w; R = 1 << V; cols = kf.evaluate(c)
    zi = peel.zero_idx(w, [0]) if cc == 0 else None
    if cc == 1:
        m = (1 << (V - 1)) | (1 << (V - 1 - w)); zi = np.arange(R) | m
    triv0 = kf.trivset(cols[:V]); zero = kf.norm(np.zeros(R, dtype=np.uint8))
    lit = {kf.norm(np.arange(R)[zi] >> (V - 1 - v) & 1 if False else (((np.arange(R) >> (V - 1 - v)) & 1)[zi]).astype(np.uint8)) for v in range(V)} | {zero}
    img = lambda wi: kf.norm(cols[wi][zi])
    x = cols[0]; y = cols[w]; AO = {kf.norm(x & y), kf.norm(x | y)}
    seen = set(); seen_img = set(); D = set(); order = []
    for gi, (op, a, b) in enumerate(c['gates']):
        wi = V + gi; n = kf.norm(cols[wi])
        if n in triv0 or n in seen: continue
        seen.add(n); order.append((gi, n, a, b))
        im = img(wi)
        if im in lit or im in seen_img: D.add(n)
        seen_img.add(im)
    viol = 0; tested = 0
    for gi, n, a, b in order:
        reader = a in (0, w) or b in (0, w)
        if reader or n in AO: continue
        ia, ib = img(a), img(b)
        # SL3: both inputs have images in {const} u {+-U} for a common U  (covers SL1/SL2: one input const)
        if ia == zero or ib == zero or ia == ib:
            tested += 1
            if n not in D: viol += 1; print('VIOLATION', gi)
    return tested, viol
fams = []
for w in (2, 3, 4):
    for nm, c in (('x', tk.ripple(w, 0)), ('m', tk.ripple(w, 1)), ('p', tk.prefix_sorter(w))):
        fams.append(c)
        for sd in range(3): fams.append(H.mask_every_layer(c, w, random.Random(sd)))
fams += tk.load_json_circs(os.path.join(peel.HERE, '..', 'experiments', 'circs_2_2_9.json'))
for f in glob.glob('hunts3/*.json'):
    try: d = json.load(open(f))
    except Exception: continue
    if 'ops' in d: fams.append(from_genome(3, d['ops'], d['A'], d['B']))
for f in glob.glob('h1_w1_s*.out') + glob.glob('hunts2/*.json'):
    for line in open(f):
        if line.startswith('{'):
            d = json.loads(line)
            if d.get('circuit'): fams.append(to_tk(d['circuit']))
T = V = 0
for c in fams:
    for cc in (0, 1):
        t, v = check(c, cc); T += t; V += v
print('families', len(fams), 'tested (gate, SL3-hypothesis) instances', T, 'violations', V)
