"""Adversarial search: two-key width-W sorter (W=3: 6 inputs) with s gates such that every valid
bottom substitution kills <= 4 classes (BottomKill 2 (W-1) 5 counterexample).
Inputs: index key*W + j, j = 0 top, j = W-1 bottom. Gates normalized (op(0,0)=0, essential, distinct, used).
SAT part (ADV=1): for every atom substitution (a_bot, b_bot) := (c, c'), c, c' in {0,1, +- prefix literals}:
  #distinct nontrivial image classes >= s - 4   (kill <= 4; N(S) = s for these circuits).
Each SAT model is re-checked in Python, including wire substitutions (Lean `bottomPeel` validity:
wire = +- member of T, T = closure of bottom-independent members derivable from prefix atoms).
Families killed >= 5 by a wire substitution are blocked and the search continues.
usage: ADV=1 python3 two_bottom3.py W s [timeout_per_call]
"""
import sys, os, itertools, threading
from pysat.solvers import Solver
from pysat.card import CardEnc

W, s = int(sys.argv[1]), int(sys.argv[2])
TO = float(sys.argv[3]) if len(sys.argv) > 3 else 120
NI = 2 * W; PTS = 1 << NI; MASK = (1 << PTS) - 1
def bit(x, i): return (x >> i) & 1
inp = [sum(bit(x, i) << x for x in range(PTS)) for i in range(NI)]
def keyv(x, k): return sum(bit(x, k * W + j) << (W - 1 - j) for j in range(W))
tgt = []
for r in range(2):
    for j in range(W):
        tt = 0
        for x in range(PTS):
            a, b = keyv(x, 0), keyv(x, 1)
            v = min(a, b) if r == 0 else max(a, b)
            tt |= ((v >> (W - 1 - j)) & 1) << x
        tgt.append(tt)
def norm(t): return t ^ MASK if t & 1 else t
LITN = {norm(i) for i in inp}
def triv(t):
    t = norm(t); return t == 0 or t in LITN
def N(fs): return len({norm(f) for f in fs if not triv(f)})
BOT = [W - 1, 2 * W - 1]
PRE = [i for i in range(NI) if i not in BOT]

cnt = [0]
def var():
    cnt[0] += 1; return cnt[0]
cl = []
g = [[var() for _ in range(PTS)] for _ in range(s)]
op = [[var() for _ in range(4)] for _ in range(s)]
sel = []
for k in range(s):
    opts = [('x', i) for i in range(NI)] + [('g', j) for j in range(k)]
    sk = []
    for slot in range(2):
        d = {o: var() for o in opts}
        enc = CardEnc.equals(lits=list(d.values()), bound=1, top_id=cnt[0]); cl += enc.clauses; cnt[0] = max(cnt[0], enc.nv)
        sk.append(d)
    for i0, o0 in enumerate(opts):
        for i1, o1 in enumerate(opts):
            if i1 <= i0: cl.append([-sk[0][o0], -sk[1][o1]])
    sel.append(sk)
    t = op[k]
    cl.append([-t[0]])
    for a0, a1, b0, b1 in ((0, 2, 1, 3), (0, 1, 2, 3)):
        x1, x2 = var(), var(); cl.append([x1, x2])
        cl += [[-x1, t[a0], t[a1]], [-x1, -t[a0], -t[a1]], [-x2, t[b0], t[b1]], [-x2, -t[b0], -t[b1]]]
    iv = [[var() for _ in range(PTS)] for _ in range(2)]
    for slot in range(2):
        for o, v in sk[slot].items():
            for p in range(PTS):
                a = iv[slot][p]
                if o[0] == 'x':
                    cl.append([-v, a if bit(inp[o[1]], p) else -a])
                else:
                    b = g[o[1]][p]; cl += [[-v, -a, b], [-v, a, -b]]
    for p in range(PTS):
        a, b, y = iv[0][p], iv[1][p], g[k][p]
        for va in (0, 1):
            for vb in (0, 1):
                tv = op[k][2 * va + vb]; la = -a if va else a; lb = -b if vb else b
                cl += [[la, lb, -tv, y], [la, lb, tv, -y]]
outsel = []
for r in range(2 * W):
    ch = []
    for k in range(s):
        for neg in (0, 1):
            v = var(); ch.append(v)
            for p in range(PTS):
                want = bit(tgt[r], p) ^ neg
                cl.append([-v, g[k][p] if want else -g[k][p]])
    cl.append(ch); outsel.append(ch)
for k in range(s):
    cl.append([sel[j][sl][('g', k)] for j in range(k + 1, s) for sl in range(2)] +
              [outsel[r][2 * k + neg] for r in range(2 * W) for neg in (0, 1)])
def differ(fa, fb, pts_, pol):
    """aux literal d -> exists x in pts_ with fa(x) xor fb(x) != pol ... (fa, fb give SAT literal or const per x)"""
    d = var(); ors = []
    for x in pts_:
        u, v = fa(x), fb(x)
        e = var(); ors.append(e)
        # e -> (u xor v) == 1 xor pol  i.e. u != v (pol=0) or u == v (pol=1)
        def lit(z, val):  # literal asserting z == val, z is int var or bool const
            if isinstance(z, bool): return None if z == val else False
            return z if val else -z
        for uv in (0, 1):
            for vv in (0, 1):
                if (uv ^ vv) == (1 ^ pol): continue
                # forbid e with u=uv, v=vv
                c = [-e]; ok = True
                for z, val in ((u, uv), (v, vv)):
                    if isinstance(z, bool):
                        if z != bool(val): ok = False
                    else:
                        c.append(-z if val else z)
                if ok: cl.append(c)
    cl.append([-d] + ors)
    return d
# distinct gate functions
for j in range(s):
    for k in range(j + 1, s):
        cl.append([differ(lambda x: g[j][x], lambda x: g[k][x], range(PTS), 0)])

def sub_point(x, ca, cb):
    """prefix point x (full index with bottom bits ignored) -> full point with bottom bits ca(x), cb(x)."""
    y = x & ~((1 << BOT[0]) | (1 << BOT[1]))
    return y | bit(ca, x) << BOT[0] | bit(cb, x) << BOT[1]
prefpts = [x for x in range(PTS) if bit(x, BOT[0]) == 0 and bit(x, BOT[1]) == 0]
LITS = [0, MASK] + [inp[i] for i in PRE] + [inp[i] ^ MASK for i in PRE]
if os.environ.get('ADV'):
    for ca in LITS:
        for cb in LITS:
            im = lambda k: (lambda x: g[k][sub_point(x, ca, cb)])
            reps = []
            for k in range(s):
                rk = var(); reps.append(rk)
                conds = []
                # nontrivial: differs from 0 and from 1 (up to complement: from const 0 both polarities)
                conds.append(differ(im(k), lambda x: False, prefpts, 0))
                conds.append(differ(im(k), lambda x: False, prefpts, 1))
                for i in PRE:
                    conds.append(differ(im(k), lambda x, i=i: bool(bit(x, i)), prefpts, 0))
                    conds.append(differ(im(k), lambda x, i=i: bool(bit(x, i)), prefpts, 1))
                for j in range(k):
                    conds.append(differ(im(k), im(j), prefpts, 0))
                    conds.append(differ(im(k), im(j), prefpts, 1))
                for c in conds: cl.append([-rk, c])
            enc = CardEnc.atleast(lits=reps, bound=s - 4, top_id=cnt[0]); cl += enc.clauses; cnt[0] = max(cnt[0], enc.nv)

def depends_bottom(t):
    return any(bit(t, x) != bit(t, x ^ (1 << i)) for x in range(PTS) for i in BOT)
def compose(f, ca, cb):
    out = 0
    for x in range(PTS):
        out |= bit(f, sub_point(x, ca, cb)) << x
    return out
OPS = range(16)
def apply(o, u, v):
    r = 0
    for x in range(PTS): r |= bit(o, 2 * bit(u, x) + bit(v, x)) << x
    return r
def kill(fam):
    wires = set(inp[i] for i in PRE); T = []
    indep = [f for f in fam if not depends_bottom(f)]
    changed = True
    while changed:
        changed = False
        for f in indep:
            if f in T: continue
            ws = list(wires)
            if any(apply(o, u, v) == f for u in ws for v in ws for o in OPS):
                T.append(f); wires.add(f); changed = True
    cands = set(LITS) | set(T) | {t ^ MASK for t in T}
    n0 = N(fam); best, arg = -99, None
    for ca in cands:
        for cb in cands:
            kk = n0 - N([compose(f, ca, cb) for f in fam])
            if kk > best: best, arg = kk, (ca, cb)
    return best, len(T), arg

S = Solver(name=os.environ.get('SV', 'cadical153'), bootstrap_with=cl)
print(f"W={W} s={s} vars={cnt[0]} clauses={len(cl)} adv={bool(os.environ.get('ADV'))}", flush=True)
found = 0
while True:
    timer = threading.Timer(TO, S.interrupt); timer.start()
    res = S.solve_limited(expect_interrupt=True); timer.cancel()
    if res is None: print("UNKNOWN (timeout)", flush=True); break
    if res is False: print("UNSAT", flush=True); break
    m = set(l for l in S.get_model() if l > 0)
    fam = [sum(1 << p for p in range(PTS) if g[k][p] in m) for k in range(s)]
    found += 1
    kb, nT, arg = kill(fam)
    print(f"model {found}: N={N(fam)} best kill (with wires) {kb}, |T|={nT}", flush=True)
    if kb <= 4:
        print("COUNTEREXAMPLE family:", [hex(f) for f in fam], flush=True)
        for k in range(s):
            ins = [next(o for o, v in sel[k][sl].items() if v in m) for sl in range(2)]
            print(" gate", k, ins, [int(op[k][t] in m) for t in range(4)], flush=True)
        break
    if not os.environ.get('ADV'): break
    ins = []
    for k in range(s):
        ink = var(); ins.append(ink)
        for f in fam:
            S.add_clause([ink] + [(-g[k][p] if bit(f, p) else g[k][p]) for p in range(PTS)])
    S.add_clause([-x for x in ins])
