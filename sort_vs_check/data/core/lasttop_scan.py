"""Scan known 3-key sorter circuits: restrict two tops to 0 (residual T), last top t.
Report N T, N(T|t:=0), drop, and whether T has an XOR mask g = t xor h (h a t-free wire of T or atom).
Gate format: [a, b, op] with op[2*u+v]; wires: inputs 0..m-1 (bit pos(i,j) = i*w + j, j = 0 top), gates m+k.
usage: lasttop_scan.py circuit.json ..."""
import sys, json, itertools
def run(path):
    c = json.load(open(path)); n, w = c['n'], c['w']; m = n * w; Z = 1 << m; FULL = (1 << Z) - 1
    assert n == 3
    VAR = [sum(1 << z for z in range(Z) if (z >> p) & 1) for p in range(m)]
    tab = list(VAR); tab_m1 = 0
    for gt in c['gates']:
        if isinstance(gt[0], list): op, a, b = gt          # [op, a, b] format (wire -1 = false)
        else: a, b, op = gt
        A = 0 if a == -1 else tab[a]; B = 0 if b == -1 else tab[b]; r = 0
        for u, v in itertools.product((0, 1), repeat=2):
            if op[2 * u + v]: r |= (A if u else FULL ^ A) & (B if v else FULL ^ B)
        tab.append(r)
    S = set(tab[m:])
    def upd(f, t, cv):
        M = VAR[t]; s = 1 << t
        if cv: h = f & M; return h | (h >> s)
        h = f & (FULL ^ M); return h | (h << s)
    norm = lambda f: FULL ^ f if f & 1 else f
    LITS = {0, FULL} | set(VAR) | {FULL ^ v for v in VAR}
    N = lambda T: len({norm(f) for f in T if f not in LITS})
    img = lambda T, t, cv: {upd(f, t, cv) for f in T}
    out = []
    for i, j, k in itertools.permutations(range(3)):
        if i > j: continue
        T = img(img(S, i * w, False), j * w, False); t = k * w
        T0 = img(T, t, False)
        wires = {norm(f) for f in T} | {norm(v) for v in VAR} | {0}
        xm = am = False
        for g in T:
            if g in LITS or upd(g, t, False) == upd(g, t, True): continue
            g0, g1 = upd(g, t, False), upd(g, t, True)
            if g1 == FULL ^ g0 and g0 not in (0, FULL) and norm(g0) in wires: xm = True
            if (g0 in (0, FULL) and norm(g1) in wires) or (g1 in (0, FULL) and norm(g0) in wires): am = True
        out.append((i, j, k, N(T), N(T0), N(T) - N(T0), 'xor-read' if xm else '-', 'and-read' if am else '-'))
    return w, len(c['gates']), out
for p in sys.argv[1:]:
    w, G, out = run(p)
    print(p, 'w', w, 'gates', G)
    for r in out: print('  tops0', r[:2], 'last', r[2], 'N T', r[3], 'N T0', r[4], 'drop', r[5], r[6], r[7])
