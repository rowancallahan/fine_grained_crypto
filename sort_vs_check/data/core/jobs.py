"""(c) per-layer jobs. For a circuit (sorter or checker), per cone gate: support layers (bit positions
0=MSB.. on which the function depends). Reports
 - histogram by (min layer, max layer) of the support  [local = min==max; prefix = min==0<max; ...]
 - gates killed (non-trivial -> trivial) when the top layer of all three keys is fixed to 0, split by support
 - classes of cone gates (mod complement) per 'deepest layer'
usage: jobs.py CIRCUIT.json"""
import sys, collections
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from positions import load, cone, evaluate, trivial, norm

def run(path):
    n, W, gates, outs = load(path); N = n*W; cn = cone(N, gates, outs)
    rest = {p: ('v', p, 0) for p in range(N)}
    T, vt, full = evaluate(n, W, gates, rest)
    R = 1 << N
    def depends(t, p):
        # flip bit p of row index: compare t with t shifted
        V = N; i = V-1-p if False else None
        return None
    # variable p has index p in sorted order of vs (= p), table bit r set iff bit p of r set
    def dep(t, p):
        m = vt[p]; s = 1 << p
        return ((t & m) >> s) != (t & ~m & full)
    sup = {}
    for g in cn:
        L = {p//1 % W for p in range(N) if dep(T[g], p)}
        L = {p % W for p in range(N) if dep(T[g], p)}
        sup[g] = L
    hist = collections.Counter(); cls = {}
    for g in cn:
        L = sup[g]; k = (min(L), max(L)) if L else None
        hist[k] += 1
    # top-layer kill
    rest0 = {p: (('c', 0) if p % W == 0 else ('v', p, 0)) for p in range(N)}
    T0, vt0, full0 = evaluate(n, W, gates, rest0)
    dead = [g for g in cn if not trivial(T[g], vt, full) and trivial(T0[g], vt0, full0)]
    dh = collections.Counter((min(sup[g]), max(sup[g])) for g in dead)
    # distinct classes
    dc = len({norm(T[g], full) for g in dead})
    def ncls(Tt, vtt, ff): return len({norm(Tt[g], ff) for g in cn if not trivial(Tt[g], vtt, ff)})
    N0, N1 = ncls(T, vt, full), ncls(T0, vt0, full0)
    print(f"{path.split('/')[-1]} n={n} w={W} cone={len(cn)}  classes N={N0}, after zeroing 3 tops N={N1}, class drop={N0-N1}")
    print("  support (min,max layer) histogram:", dict(sorted(hist.items(), key=lambda x: str(x[0]))))
    print(f"  killed by zeroing all three top bits: {len(dead)} gates, {dc} classes; by support {dict(sorted(dh.items()))}")
    print(f"  per layer j: gates with max-support-layer = j:", [sum(1 for g in cn if sup[g] and max(sup[g]) == j) for j in range(W)])
if __name__ == '__main__':
    for p in sys.argv[1:]: run(p)
