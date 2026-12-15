"""Restrictions (constants + literal identifications), structural simplification, alive/dead/overlap counts.
alive(rho) = original gates that create a fresh, non-constant, non-literal node reachable from an output after
constant folding + identification + structural hashing (semantic duplicates are NOT detected: counts are upper
bounds on alive, lower bounds on dead).  usage: python3 place_rec_restrict.py"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place_rec import build, B

def simplify(c, outs, rho, N):
    nodes = {}; info = {}; nid = [N]; img = []; fresh = []
    def lit_of_tt(ia, ib, h):    # h indexed 2xa+xb, ia<ib distinct
        if h[0] == h[1] and h[2] == h[3]:
            return (None, h[0]) if h[0] == h[2] else (ia, h[0])   # depends on xa only: h(xa)=h[2*xa]
        if h[0] == h[2] and h[1] == h[3]: return (None, h[0]) if h[0] == h[1] else (ib, h[0])
        w = sum(h)
        if w in (1, 3):
            p = h.index(1 if w == 1 else 0); k = ('A', ia, ib, p); neg = 0 if w == 1 else 1
        else: k = ('X', ia, ib); neg = h[0]
        if k not in nodes: nodes[k] = nid[0]; info[nid[0]] = k; nid[0] += 1; lit_of_tt.f = True
        else: lit_of_tt.f = False
        return (nodes[k], neg)
    def lit1(i, h):  # function of one base node i: h(0),h(1)
        return (None, h[0]) if h[0] == h[1] else (i, h[0])
    def val(l): return l
    def L(v):
        r = rho.get(v)
        if r is None: return (v, 0)
        return (None, r[1]) if r[0] == 'c' else (r[1], r[2])
    base = [L(v) for v in range(N)]
    def get(i): return base[i] if i < N else img[i - N]
    for (a, b, op) in c.g:
        (ia, na), (ib, nb) = get(a), get(b)
        lit_of_tt.f = False
        if ia is None and ib is None: r = (None, op[2 * na + nb]); f = False
        elif ia is None: r = lit1(ib, [op[2 * na + (x ^ nb)] for x in (0, 1)]); f = False
        elif ib is None: r = lit1(ia, [op[2 * (x ^ na) + nb] for x in (0, 1)]); f = False
        elif ia == ib: r = lit1(ia, [op[2 * (x ^ na) + (x ^ nb)] for x in (0, 1)]); f = False
        else:
            h = [op[2 * (xa ^ na) + (xb ^ nb)] for xa in (0, 1) for xb in (0, 1)]
            if ia > ib: ia, ib = ib, ia; h = [h[0], h[2], h[1], h[3]]
            r = lit_of_tt(ia, ib, h); f = lit_of_tt.f and r[0] is not None and r[0] in info
        img.append(r); fresh.append(f)
    # reachability
    reach = set(); st = []
    for o in outs:
        l = o if isinstance(o, tuple) and o[0] != 'c' else None
    def out_lit(o):
        if isinstance(o, tuple): return (None, o[1])
        return get(o)
    for o in outs:
        i = out_lit(o)[0]
        if i is not None: st.append(i)
    while st:
        i = st.pop()
        if i in reach or i < N: continue
        reach.add(i); k = info[i]; st += [k[1], k[2]]
    alive = {g for g in range(len(c.g)) if fresh[g] and img[g][0] in reach}
    return alive, (info, out_lit, get)

def check(c, outs, rho, N, trials=50, seed=0):
    """evaluate simplified circuit vs original on random free-var values"""
    rng = random.Random(seed); alive, (info, out_lit, get) = simplify(c, outs, rho, N)
    for _ in range(trials):
        fv = [rng.randrange(2) for _ in range(N)]
        x = []
        for v in range(N):
            r = rho.get(v); x.append(fv[v] if r is None else (r[1] if r[0] == 'c' else fv[r[1]] ^ r[2]))
        vals = c.ev(x, 1); memo = {}
        def nv(i):
            if i < N: return fv[i]
            if i in memo: return memo[i]
            k = info[i]; a, b = nv(k[1]), nv(k[2])
            memo[i] = (a & b if False else (1 if (2 * a + b) == k[3] else 0)) if k[0] == 'A' else a ^ b
            return memo[i]
        for o in outs:
            want = o[1] if isinstance(o, tuple) else vals[o]
            i, ng = out_lit(o); got = ng if i is None else nv(i) ^ ng
            if want != got: return False
    return True

# ---- restriction builders -----------------------------------------------------------------------
def xv(n, w, i, t): return i * w + t
def av(n, w, b, i, u): return n * w + i * b + u
def split(n, w, b, keys, lev, mode, rho):
    """pair consecutive class keys; fix bit lev of data and advice. mode 'c': even->0, odd->1 (R0); 's': odd = NOT even (R1)."""
    for k in range(0, len(keys), 2):
        k0, k1 = keys[k], keys[k + 1]
        if mode == 'c':
            for kk, v in ((k0, 0), (k1, 1)): rho[xv(n, w, kk, lev)] = ('c', v); rho[av(n, w, b, kk, lev)] = ('c', v)
        else:
            s = xv(n, w, k0, lev); rho[s] = None; rho.pop(s)
            rho[xv(n, w, k1, lev)] = ('l', s, 1); rho[av(n, w, b, k0, lev)] = ('l', s, 0); rho[av(n, w, b, k1, lev)] = ('l', s, 1)
def const_class(n, w, b, keys, lev, rankbase, rho):
    """make a class's keys constant: data bits > lev = 0, advice bits > lev = bits of rank rankbase+idx"""
    for idx, k in enumerate(keys):
        for t in range(lev + 1, w): rho[xv(n, w, k, t)] = ('c', 0)
        r = rankbase + idx
        for u in range(lev + 1, b): rho[av(n, w, b, k, u)] = ('c', (r >> (b - 1 - u)) & 1)
def sizes(S): return {k: len(v) for k, v in S.items()}
def level_report(c, outs, n, w, b, N, keys, lev, rb, base):
    m = len(keys); lo, up = keys[0::2], keys[1::2]
    r0 = dict(base); split(n, w, b, keys, lev, 'c', r0)
    r1 = dict(base); split(n, w, b, keys, lev, 's', r1)
    rL = dict(r0); const_class(n, w, b, up, lev, rb + m // 2, rL)
    rU = dict(r0); const_class(n, w, b, lo, lev, rb, rU)
    A = {nm: simplify(c, outs, r, N)[0] for nm, r in (('base', base), ('R1', r1), ('R0', r0), ('L', rL), ('U', rU))}
    ok = all(check(c, outs, r, N, 20) for r in (r0, r1, rL, rU))
    L, U, R0, R1 = A['L'], A['U'], A['R0'], A['R1']
    return dict(m=m, lev=lev, size=len(c.g), base=len(A['base']), R1=len(R1), R0=len(R0), L=len(L), U=len(U), LcapU=len(L & U),
                LcupU=len(L | U), R0_not_LU=len(R0 - (L | U)), dead0=len(A['base']) - len(R0), swapgates=len(R1 - R0),
                R1minusR0_inL_or_U=len((R1 - R0) & (L | U)), ok=ok), r0, rL, A
def recurse(name, n, w, maxlev=None):
    c, outs, (n, w, b) = build(name, n, w); N = n * w + n * b; rows = []
    keys = list(range(n)); base = {}; lev = 0; rb = 0
    while len(keys) >= 2 and lev < w and (maxlev is None or lev < maxlev):
        rep, r0, rL, A = level_report(c, outs, n, w, b, N, keys, lev, rb, base); rows.append(rep)
        base = rL; keys = keys[0::2]; lev += 1      # descend into lower class (rank base unchanged)
    return rows
if __name__ == '__main__':
    hdr = ['m', 'size', 'base', 'R1', 'R0', 'L', 'U', 'LcapU', 'R0_not_LU', 'dead0', 'swapgates', 'R1minusR0_inL_or_U', 'ok']
    print('construction n w | level m | gates alive in: base(in-class) R1(s free) R0(s=0) L U | L&U | R0\\(L|U) | dead0=base-R0 | R1\\R0 (swap-layer gates) | R1\\R0 inside L|U | simplify-check')
    for name in sys.argv[1:] or ['mux', 'ranknet', 'sorter', 'benes4', 'half_mux', 'half_rank']:
        for n in ((4,) if name == 'benes4' else (4, 8)):
            for w in (2, 3, 4):
                if name.startswith('half') and w < 2: continue
                for rep in recurse(name, n, w):
                    print(name, n, w, '|', 'lev', rep['lev'], '|', ' '.join(f"{h}={rep[h]}" for h in hdr), flush=True)
