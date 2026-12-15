"""Run layer-peel classification over all families.  usage: layerclass_run.py [c]   (c = peeled constant, default 0)
Families: fams.json (verified sorters collected from origin/main, machine-motif, two-key data trees), generated ripple xor/mux/prefix w=2..5,
masked rewrites (build_masked), annealed circuits rebuilt from RESULT lines in twokey/*.out."""
import sys, os, json, glob, random, re, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
TK = os.environ.get('TK', '/tmp/claude-0/s/747635350021/scratchpad/tk/sort_vs_check/data/twokey')
sys.path.insert(0, TK); import numpy as np
import layerclass_lib as L
import tk as TKM
c = int(sys.argv[1]) if len(sys.argv) > 1 else 0

def conv(gs): return [(a, b, tuple(op)) for op, a, b in gs]
fams = []
for f in json.load(open(os.path.join(HERE, 'layerclass_inputs', 'fams.json'))):
    fams.append({'name': 'file:' + f['src'], 'w': f['w'], 'gates': [(a, b, tuple(op)) for a, b, op in f['gates']]})
for w in range(2, 6):
    for nm, cc in (('ripple_xor', TKM.ripple(w, 0)), ('ripple_mux', TKM.ripple(w, 1)), ('prefix', TKM.prefix_sorter(w))):
        fams.append({'name': 'gen:%s_w%d' % (nm, w), 'w': w, 'gates': conv(cc['gates'])})
# masked rewrites
def build_masked(c, w, rng):   # copied from twokey/theory/ls_peel.py
    V = 2 * w; pre = []; sub = {}; n = V
    for j in range(w - 1):
        cand = [v for v in range(V) if v % w > j]
        h1 = rng.choice(cand); h2 = rng.choice(cand)
        pre += [((0, 1, 1, 0), j, h1), ((0, 1, 1, 0), w + j, h2), ((0, 1, 1, 0), n, h1), ((0, 1, 1, 0), n + 1, h2)]
        sub[j] = n + 2; sub[w + j] = n + 3; n += 4
    off = len(pre)
    f = lambda a: sub.get(a, a) if a < V else a + off
    return pre + [(op, f(a), f(b)) for op, a, b in c['gates']]
for w in (2, 3, 4):
    for kind in ('ripple', 'prefix', 'mux'):
        base = {'ripple': TKM.ripple(w, 0), 'prefix': TKM.prefix_sorter(w), 'mux': TKM.ripple(w, 1)}[kind]
        for seed in range(6):
            rng = random.Random(seed); V = 2 * w
            pre = build_masked(base, w, rng)
            fams.append({'name': 'mask:%s_w%d_s%d' % (kind, w, seed), 'w': w, 'gates': conv(pre)})
# annealed
for f in glob.glob(os.path.join(TK, '**', '*.out'), recursive=True):
    for line in open(f):
        if line.startswith('RESULT '):
            try: d = json.loads(line[7:])
            except Exception: continue
            if 'ops' not in d or d.get('missing', 1) != 0: continue
            w = d['w']; ops = d['ops']
            gs = []
            for o, a, b in zip(ops, d['A'], d['B']):
                gs.append((a, b, tuple((o >> (3 - k)) & 1 for k in range(4))))
            fams.append({'name': 'ls:%s#%d' % (os.path.basename(f), len(fams)), 'w': w, 'gates': gs})
print('candidate families', len(fams))
good = []; ctxs = {}
for fm in fams:
    w = fm['w']; ctx = ctxs.setdefault(w, L.Ctx(w))
    try:
        cols = L.evaluate(ctx, fm['gates']); outs = L.find_outputs(ctx, cols)
    except Exception as e:
        continue
    if any(o is None for o in outs): continue
    good.append(fm)
print('valid sorter families', len(good), collections.Counter(f['w'] for f in good))
rows = []
for fm in good:
    r = L.peel_family(fm['w'], fm['gates'], c=c, ctx=ctxs[fm['w']])
    rows.append({'name': fm['name'], 'w': fm['w'], 'size': len(fm['gates']), 'layers': r})
json.dump(rows, open(os.path.join(HERE, 'layerclass_results_c%d.json' % c), 'w'))
print('done', len(rows))
