"""Top-layer analysis of a two-key sorter circuit F (tk format).  For each (t,c): 
E-classes (functions of (x,y) only, other than AND/OR), step-1 kills (t:=c), step-2 kills (t':=c), total Z(0,c),
and functional top-layer substitution (x:=h^f, y:=h^f, h a wire indep of x,y; conv A/B)."""
import sys, os, json, numpy as np
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); sys.path.insert(0, HERE)
import tk, kf, func

def twovar_classes(c, cols):
    w = c['w']; V = 2 * w; x, y = 0, w
    # classes of gate functions depending only on x,y
    out = set()
    for gi in range(len(c['gates'])):
        t = cols[V + gi]
        if func.depends(c, cols, V + gi, x) is False and func.depends(c, cols, V + gi, y) is False: continue
        dep_other = any(func.depends(c, cols, V + gi, v) for v in range(V) if v not in (x, y))
        if dep_other: continue
        n = kf.norm(t)
        if n in kf.trivset(cols[:V]): continue
        out.add(n)
    return out

def analyze(c):
    cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
    w = c['w']; V = 2 * w; x, y = 0, w
    N0 = tk.N_of(cols, V)
    res = {'N': N0, 'E': len(twovar_classes(c, cols)) - 2}
    for t, tp in ((x, y), (y, x)):
        for cc in (0, 1):
            k1 = tk.kills(c, cols, {t: ('c', cc)})
            kt = tk.kills(c, cols, {x: ('c', cc), y: ('c', cc)})
            res[f't={"xy"[t==y]},c={cc}'] = (k1, kt - k1)
    # functional
    best = {}
    for conv in 'AB':
        bk = (-1, None)
        for h in range(V, V + len(c['gates'])):
            if func.depends(c, cols, h, x) or func.depends(c, cols, h, y): continue
            for cf in (0, 1):
                k, _ = func.func_kills(c, cols, 0, h, cf, conv)
                if k > bk[0]: bk = (k, (h, cf))
        best[conv] = bk
    res['func'] = best
    return res

if __name__ == '__main__':
    for w in (2, 3):
        for nm, cc in [('xor', tk.ripple(w, 0)), ('mux', tk.ripple(w, 1)), ('prefix', tk.prefix_sorter(w))]:
            print(nm, w, analyze(cc))
    circs = tk.load_json_circs(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json'))
    import collections
    cnt = collections.Counter()
    for c in circs:
        r = analyze(c)
        cnt[(r['E'], tuple(r[k] for k in ('t=x,c=0', 't=x,c=1', 't=y,c=0', 't=y,c=1')))] += 1
    for k, v in sorted(cnt.items()): print('min22', k, v)
