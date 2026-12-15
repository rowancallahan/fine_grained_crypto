"""Independent check of the H3 counterexample to ThinMaskedOpen3, written from the Lean definitions
(Threshold.lean, TwoKey.lean, TwoKeyFive.lean, CheckerExact.lean, Defs.lean), not from thinmask.py.
Truth tables are Python ints over 2^m assignments; assignment z has variable p at bit p of z.
Gate format: [op, a, b] with op[2*u+v] the value on inputs (u, v); wire -1 is the constant false.
usage: python3 indep_check.py family.json"""
import sys, json, itertools
c = json.load(open(sys.argv[1]))
n, w = c['n'], c['w']; m = n * w; Z = 1 << m; FULL = (1 << Z) - 1
pos = lambda i, j: i * w + j

# ---- IsSort, by direct evaluation on every input (no truth-table code) ----
def run(z):
    val = {p: (z >> p) & 1 for p in range(m)}; val[-1] = 0
    for k, (op, a, b) in enumerate(c['gates']):
        val[m + k] = op[2 * val[a] + val[b]]
    return [val[o] for o in c['outputs']]
keyv = lambda bits, i: sum(bits[pos(i, j)] << (w - 1 - j) for j in range(w))   # MSB first
for z in range(Z):
    xin = [(z >> p) & 1 for p in range(m)]; y = run(z)
    ki = sorted(keyv(xin, i) for i in range(n)); ko = [keyv(y, i) for i in range(n)]
    assert ko == ki, (z, ko, ki)                      # Rearrangement and SortedKeys
print('IsSort: ok on', Z, 'inputs')

# ---- truth tables ----
VAR = [sum(1 << z for z in range(Z) if (z >> p) & 1) for p in range(m)]
tab = {-1: 0, **{p: VAR[p] for p in range(m)}}
for k, (op, a, b) in enumerate(c['gates']):
    A, B = tab[a], tab[b]; r = 0
    for u, v in itertools.product((0, 1), repeat=2):
        if op[2 * u + v]:
            r |= (A if u else FULL ^ A) & (B if v else FULL ^ B)
    tab[m + k] = r
S = {tab[m + k] for k in range(len(c['gates']))}      # the SL family = gate functions
for o in c['outputs']:
    assert o < 0 or o < m or tab[o] in S              # IsWire S (F . p)

def upd(f, t, cv):                                    # precomp (upd t cv) f
    M = VAR[t]; s = 1 << t
    if cv: h = f & M; return h | (h >> s)
    h = f & (FULL ^ M); return h | (h << s)
norm = lambda f: FULL ^ f if f & 1 else f
LITS = {0, FULL} | set(VAR) | {FULL ^ v for v in VAR}
triv = lambda f: f in LITS
atom = lambda f: f in {0, FULL} or f in VAR
N = lambda T: len({norm(f) for f in T if not triv(f)})
img = lambda T, t, cv: {upd(f, t, cv) for f in T}
indep = lambda t, f: upd(f, t, False) == f
def swap(f, x, y):
    r = 0
    for z in range(Z):
        if (f >> z) & 1:
            bx, by = (z >> x) & 1, (z >> y) & 1
            r |= 1 << (z & ~((1 << x) | (1 << y)) | (by << x) | (bx << y))
    return r
_sc = {}
def sym2(x, y, f):
    k = (x, y, f)
    if k not in _sc: _sc[k] = swap(f, x, y) == f
    return _sc[k]
def twovar(T, x, y):
    return {norm(f) for f in T if not triv(f) and all(indep(p, f) for p in range(m) if p not in (x, y))}
def thru(t, g, f):                                    # exists K, f z = K (g z) (upd t false z)
    for z in range(Z):
        if not (z >> t) & 1:
            z1 = z | (1 << t)
            if (g >> z) & 1 == (g >> z1) & 1 and (f >> z) & 1 != (f >> z1) & 1:
                return False
    return True
def masked(t, cv, T):                                 # Mask.Masked t cv T
    isw = lambda h: atom(h) or h in T
    for g in T:
        if triv(g) or indep(t, g): continue
        g0, g1 = upd(g, t, False), upd(g, t, True)
        for h in {g0, FULL ^ g0, g1, FULL ^ g1}:
            if h in (0, FULL) or not isw(h) or not indep(t, h): continue
            if not (g0 in (0, FULL, h, FULL ^ h) and g1 in (0, FULL, h, FULL ^ h)): continue
            if not all(thru(t, g, f) for f in T if not triv(f)): continue
            alt1 = all(norm(f) == norm(g) for f in T if not triv(f) and not indep(t, f))
            alt2 = upd(g, t, cv) not in (0, FULL)
            if alt1 or alt2: return True
    return False

NS = N(S); found = 0
for i in range(n):
    a, b = [k for k in range(n) if k != i]
    S2 = img(S, pos(i, 0), False)
    if not N(S2) + 3 <= NS: continue
    x, y = pos(a, 0), pos(b, 0)
    conc = N(S2) - N(img(img(S2, x, False), y, False))
    nokill4 = all(not N(img(S, pos(k, 0), cv)) + 4 <= NS for k in range(n) for cv in (False, True))
    tv = twovar(S2, x, y)
    symh = [h for h in S2 if not triv(h) and sym2(x, y, h)]
    mk = {}
    for t, tp in ((x, y), (y, x)):
        for g in S2:
            if triv(g) or sym2(x, y, g): continue
            ok = True
            for cv in (False, True):
                gc = upd(g, t, cv)
                if not (triv(gc) or norm(gc) in {norm(upd(h, t, cv)) for h in symh}):
                    ok = False; break
            if not ok: continue
            if len(tv | {norm(g)}) != 3: continue
            if t not in mk: mk[t] = masked(tp, False, img(S2, t, False))
            if not mk[t]: continue
            found += 1
            print(f'hyps hold: i={i} t={t} kill_i={NS - N(S2)} conclusion kill={conc} NoKill4={nokill4}',
                  'COUNTEREXAMPLE' if conc < 5 else '')
            break
print('N S =', NS, '| instances', found)
