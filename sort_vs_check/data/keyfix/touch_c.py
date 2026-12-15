"""Lemma T count: |T_k| = classes (up to complement, nontrivial) every gate of which has a direct input that is a variable of key k.
Compare with actual loss(k:=0), loss(k:=1) and 2w. Also |T_k union O_k| where O_k = classes of min (0) / max (1) outputs."""
import sys, json
import verify_sl as V, kf
def run(c, name):
    R = V.checks(c); n, w, Vv = c['n'], c['w'], R['V']
    S, F = R['S'], R['FULL']
    triv = {0} | {V.canon(x, S, F) for x in R['var']}
    cls = {}
    for t, (op, a, b) in enumerate(c['gates']):
        cl = V.canon(R['wires'][Vv + t], S, F)
        if cl in triv: continue
        cls.setdefault(cl, []).append((a, b))
    want = R['want']
    print(f"{name} n={n} w={w} N={len(cls)}")
    for k in range(n):
        keyv = set(range(k * w, k * w + w))
        T = {cl for cl, gs in cls.items() if all(a in keyv or b in keyv for a, b in gs)}
        O0 = {V.canon(want[j], S, F) for j in range(w)} - triv
        O1 = {V.canon(want[(n-1)*w + j], S, F) for j in range(w)} - triv
        l0, l1 = V.keyloss(c, R, k, 0), V.keyloss(c, R, k, (1 << w) - 1)
        print(f"  key{k}: |T|={len(T)} |T u O0|={len(T|O0)} |T u O1|={len(T|O1)}  loss0={l0} loss1={l1}  (2w={2*w})")
for f in sys.argv[1:]:
    if f.startswith('net:'):
        n, w = map(int, f[4:].split(',')); run(kf.network_sorter(n, w), f)
    else: run(json.load(open(f)), f)
