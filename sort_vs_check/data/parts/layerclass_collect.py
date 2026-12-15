"""Collect verified two-key (n=2) sorter circuits from the data trees (extracted from origin/* branches) -> layerclass_inputs/fams.json"""
import sys, os, json, glob, hashlib
import numpy as np
ROOTS = sys.argv[1:]
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'layerclass_inputs', 'fams.json')
def evalc(w, gates):
    V = 2*w; idx = np.arange(1 << V, dtype=np.int64)
    cols = [((idx >> (V-1-v)) & 1).astype(np.uint8) for v in range(V)]
    for a, b, op in gates:
        A = cols[a]; B = cols[b]; t = np.zeros_like(A)
        for k,(p,q) in enumerate(((0,0),(0,1),(1,0),(1,1))):
            if op[k]: t |= ((A==p)&(B==q)).astype(np.uint8)
        cols.append(t)
    return cols, idx
def ok(w, gates, outs):
    cols, idx = evalc(w, gates); V = 2*w
    a = (idx >> w) & ((1<<w)-1); b = idx & ((1<<w)-1)
    mn = np.minimum(a,b); mx = np.maximum(a,b)
    for j in range(w):
        if not np.array_equal(cols[outs[j]], ((mn >> (w-1-j)) & 1).astype(np.uint8)): return False
        if not np.array_equal(cols[outs[w+j]], ((mx >> (w-1-j)) & 1).astype(np.uint8)): return False
    return True
seen = {}; fams = []
def consider(src, c):
    try:
        if c.get('n') != 2: return
        w = c['w']; 
        if w < 2 or w > 5: return
        gates = [(g[0], g[1], tuple(g[2])) for g in c['gates']]; outs = c['outputs']
        if len(outs) != 2*w or any(len(g) != 3 for g in c['gates']): return
        for t,(a,b,op) in enumerate(gates):
            if not (0 <= a < 2*w+t and 0 <= b < 2*w+t): return
        if not ok(w, gates, outs): return
    except Exception: return
    h = hashlib.md5(json.dumps([w, gates, outs]).encode()).hexdigest()
    if h in seen: return
    seen[h] = 1
    fams.append({'src': src, 'w': w, 'gates': gates, 'outputs': outs, 'size': len(gates)})
for root in ROOTS:
    for f in glob.glob(root + '/**/*.json', recursive=True):
        if os.path.getsize(f) > 3_000_000: continue
        try: d = json.load(open(f))
        except Exception: continue
        items = []
        if isinstance(d, list): items = d
        elif isinstance(d, dict):
            if 'gates' in d: items = [d]
            else: items = [v for v in d.values() if isinstance(v, dict) and 'gates' in v]
            for k, v in list(d.items()):
                if isinstance(v, dict) and 'gates' in v and 'n' not in v: v['n'] = 2; v['w'] = int(k) if str(k).isdigit() else v.get('w')
        for i, c in enumerate(items):
            if isinstance(c, dict) and 'gates' in c:
                if c.get('n') is None: continue
                consider(os.path.relpath(f, root) + '#%d' % i, c)
json.dump(fams, open(OUT, 'w'))
import collections
print(len(fams), sorted(collections.Counter((f['w']) for f in fams).items()))
print(sorted(collections.Counter((f['w'], f['size']) for f in fams).items())[:60])
