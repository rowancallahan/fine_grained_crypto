import sys, json, numpy as np, kf
c = json.load(open(sys.argv[1])); k = int(sys.argv[2]); val = int(sys.argv[3])
n, w = c['n'], c['w']; V = n * w
cols = kf.evaluate(c); fixed = kf.keyfix(c, cols, k, val)
sel = kf.restrict_mask(n, w, fixed)
triv0 = kf.trivset(cols[:V]); triv1 = kf.trivset([cols[v][sel] for v in range(V) if v not in fixed])
first = {}; rfirst = {}
outs = set(c['outputs'])
for gi in range(V, len(cols)):
    t = cols[gi]; a = kf.norm(t)
    if a in triv0 or a in first: continue
    first[a] = gi
    r = kf.norm(t[sel])
    tag = 'triv' if r in triv1 else ('dup of %d' % rfirst[r] if r in rfirst else None)
    if tag is None: rfirst[r] = gi
    else: print('lost gate', gi, c['gates'][gi - V], tag, 'OUTPUT %d' % c['outputs'].index(gi) if gi in outs else '')
