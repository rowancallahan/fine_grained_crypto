"""rankb_test: which 'forced' candidate functions lie in span(1,inputs,all gate wires) of stored sorters.
candidates (n keys, MSB-first bits t=0..w-1): for input pair (i,k): G[i,k,t]=[x_i[0..t]>x_k[0..t]] prefix compare, E[i,k,t]= prefix equality;
output-adjacent: EO[r,t]=[y_r[0..t]==y_{r+1}[0..t]] (functions of outputs; nonlinear in outputs).  Reports membership fraction per family."""
import sys, os, numpy as np, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P, phi_run as R

def basis_of(vecs):
    b = {}
    for v in vecs:
        while v:
            h = v.bit_length(); x = b.get(h)
            if x is None: b[h] = v; break
            v ^= x
    return b
def inspan(b, v):
    while v:
        h = v.bit_length(); x = b.get(h)
        if x is None: return False
        v ^= x
    return True

def cands(n, w):
    V = n * w; idx = np.arange(1 << V, dtype=np.int64)
    bit = lambda i, t: ((idx >> (V - 1 - (i * w + t))) & 1).astype(np.uint8)
    out = {}
    for i in range(n):
        for k in range(n):
            if i == k: continue
            gt = np.zeros(1 << V, np.uint8); eq = np.ones(1 << V, np.uint8)
            for t in range(w):
                a, b = bit(i, t), bit(k, t)
                gt = gt | (eq & a & (1 - b)); eq = eq & (1 - (a ^ b))
                out[f'G{i}{k}_{t}'] = gt.copy()
                if i < k: out[f'E{i}{k}_{t}'] = eq.copy()
    return out

def run(name, d, maxV=12):
    c = d if isinstance(d['gates'][0][2], tuple) else P.norm_circ(d)
    n, w = c['n'], c['w']
    if n * w > maxV or not P.sort_ok(c): return None
    cols, m, _ = P.evaluate(c); V = n * w
    ai = P.asint; ones = np.ones(1 << m, np.uint8)
    inputs = [cols[v] for v in range(V)]
    allg = [cols[g] for g in range(V, len(cols))]
    outs = [cols[o] for o in c['outputs']]
    Bs = basis_of([ai(ones)] + [ai(x) for x in inputs + allg])
    Bo = basis_of([ai(ones)] + [ai(x) for x in inputs + outs])
    res = {}
    for k, f in cands(n, w).items():
        res[k] = (inspan(Bs, ai(f)), inspan(Bo, ai(f)))
    return n, w, res

if __name__ == '__main__':
    tot = collections.defaultdict(lambda: collections.defaultdict(lambda: [0, 0, 0]))
    for name, d in R.fams(12):
        try: r = run(name, d)
        except Exception as e: continue
        if r is None: continue
        n, w, res = r
        for k, (s, o) in res.items():
            kind = k[0] + ('last' if int(k.split('_')[1]) == w - 1 else 'pre')
            t = tot[(n, w)][kind]; t[0] += 1; t[1] += s; t[2] += o
    for nw in sorted(tot):
        print(nw, {k: f'inSpanS {v[1]}/{v[0]} inSpanOut {v[2]}' for k, v in tot[nw].items()})
