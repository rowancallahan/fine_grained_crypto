"""Death-set census. usage: census.py fam.json [...]  (SL family JSON: n,w,gates[[op4,a,b]],outputs)
Classes = distinct non-trivial gate classes up to complement, ordered by first occurrence (gate order).
Under rho (key k := c^w) class dies if image trivial (const / +-remaining var) or equals (up to compl) image of an earlier class."""
import sys, json, numpy as np

def norm(c):
    if c['gates'] and isinstance(c['gates'][0][0], int):
        c = dict(c); c['gates'] = [[g[2], g[0], g[1]] for g in c['gates']]
    return c

def load(c):
    n, w = c['n'], c['w']; V = n*w; S = 1 << V
    a = np.arange(S)
    wires = [((a >> v) & 1).astype(bool) for v in range(V)]
    for op, x, y in c['gates']:
        A = np.zeros(S, bool) if x == -1 else wires[x]; B = np.zeros(S, bool) if y == -1 else wires[y]
        t = np.array(op, bool)
        wires.append(t[2*A.astype(int) + B.astype(int)])
    return n, w, V, S, wires

def cn(t):  # canonical up to complement
    return (~t if t[0] else t).tobytes()

def analyse(c):
    c = norm(c)
    n, w, V, S, wires = load(c)
    triv0 = {cn(np.zeros(S, bool))} | {cn(wires[v]) for v in range(V)}
    cls = []; idx = {}   # class list: key bytes, first gate, rep table
    gate_cls = {}
    for t, W in enumerate(wires[V:]):
        k = cn(W)
        if k in triv0: continue
        if k not in idx:
            idx[k] = len(cls); cls.append(dict(k=k, tab=W, gates=[t]))
        else: cls[idx[k]]['gates'].append(t)
        gate_cls[t] = idx[k]
    N = len(cls)
    outc = set()
    for o in c['outputs']:
        if o >= V and (o - V) in gate_cls: outc.add(gate_cls[o - V])
    # touching: class has a gate with a direct input var of key k
    touch = [set() for _ in range(N)]
    for t, (op, x, y) in enumerate(c['gates']):
        if t in gate_cls:
            for z in (x, y):
                if 0 <= z < V: touch[gate_cls[t]].add(z // w)
    # support keys
    sup = []
    for C in cls:
        T = C['tab']; s = set()
        for v in range(V):
            idxs = np.arange(S); 
            if (T != T[idxs ^ (1 << v)]).any(): s.add(v // w)
        sup.append(s)
    res = {}
    for k in range(n):
        for cval in (0, 1):
            keep = np.array([a for a in range(S) if all(((a >> (k*w+j)) & 1) == cval for j in range(w))])
            free = [v for v in range(V) if v // w != k]
            triv = {cn(np.zeros(len(keep), bool))} | {cn(wires[v][keep]) for v in free}
            seen = set(); D = set()
            for i, C in enumerate(cls):
                im = cn(C['tab'][keep])
                if im in triv or im in seen: D.add(i)
                seen.add(im)
            res[(k, cval)] = D
    return dict(n=n, w=w, N=N, res=res, outc=outc, touch=touch, sup=sup, cls=cls)

def classify(A, k, shared):
    r = dict(reader=0, onlykey=0, out=0, other=0, multi_key_support=0)
    for i in shared:
        tag = False
        if k in A['touch'][i]: r['reader'] += 1; tag = True
        if A['sup'][i] <= {k}: r['onlykey'] += 1; tag = True
        if i in A['outc']: r['out'] += 1; tag = True
        if not tag: r['other'] += 1
    return r

def row(A):
    out = []
    for k in range(A['n']):
        D0, D1 = A['res'][(k, 0)], A['res'][(k, 1)]
        out.append(dict(k=k, d0=len(D0), d1=len(D1), inter=len(D0 & D1), union=len(D0 | D1), cls=classify(A, k, D0 & D1)))
    return out

if __name__ == '__main__':
    for f in sys.argv[1:]:
        c = json.load(open(f)); A = analyse(c); w = A['w']
        rs = row(A)
        mk = max(max(len(D) for D in A['res'].values()), 0)
        mink_union = min(r['union'] for r in rs)
        print(f"{f.split('/')[-1]} (n,w)=({A['n']},{w}) N={A['N']} maxkill={mk} minUnion={mink_union} 4w-2={4*w-2}")
        for r in rs: print("   ", r)

def kills_only(c, outputs_only_cone=True):
    """fast: list of kill counts for the 2n extreme fixings (gates of c all counted; prune unused first)."""
    c = norm(c)
    n, w, V, S, wires = load(c)
    triv0 = {cn(np.zeros(S, bool))} | {cn(wires[v]) for v in range(V)}
    keys = []
    seenk = set(); tabs = []
    for W in wires[V:]:
        k = cn(W)
        if k in triv0 or k in seenk: continue
        seenk.add(k); tabs.append(W)
    N = len(tabs); T = np.array(tabs)
    out = []
    for k in range(n):
        for cval in (0, 1):
            keep = [a for a in range(S) if all(((a >> (k*w+j)) & 1) == cval for j in range(w))]
            Tk = T[:, keep]
            Tk = np.where(Tk[:, :1], ~Tk, Tk)
            tr = {cn(np.zeros(len(keep), bool))} | {cn(wires[v][keep]) for v in range(V) if v // w != k}
            ims = {r.tobytes() for r in Tk} - tr
            out.append(N - len(ims))
    return out
