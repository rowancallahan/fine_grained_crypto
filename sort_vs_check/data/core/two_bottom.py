"""BottomKill 2 1 5 on all two-key width-2 sorter families of a given gate count.
Inputs (4): a1 a0 b1 b0, index key*2+bit, bit 0 = TOP. Outputs: min key, max key (4 bits), up to complement.
Gates normalized: op(0,0)=0, essential in both inputs; every gate used; distinct functions.
Enumerates circuits by SAT; blocks each family (set of gate functions) so each family is found once.
Kill (Lean definition, BottomPeel.lean): substitute a0 := c_a, b0 := c_b, where each c is
+- a constant/prefix literal or +- a member of T. Here T is the closure of bottom-independent members of S that
are derivable from prefix atoms and earlier T members. kill = N(S) - N(S o phi).
usage: python3 two_bottom.py s [max_families]
"""
import sys, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc

s = int(sys.argv[1]); MAXF = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
NI, PTS = 4, 16
def bit(x, i): return (x >> i) & 1
inp = [sum(bit(x, i) << x for x in range(PTS)) for i in range(NI)]   # truth tables, point x = sum z_i 2^i
MASK = (1 << PTS) - 1
def key(x, k): return 2 * bit(x, 2 * k) + bit(x, 2 * k + 1)          # bit0 = top
tgt = []
for r in range(2):        # r=0 min, r=1 max
    for j in range(2):
        tt = 0
        for x in range(PTS):
            a, b = key(x, 0), key(x, 1)
            v = min(a, b) if r == 0 else max(a, b)
            tt |= ((v >> (1 - j)) & 1) << x
        tgt.append(tt)

def norm(t): return t ^ MASK if t & 1 else t
def triv(t):
    t = norm(t)
    return t == 0 or t in {norm(i) for i in inp}
def N(fs): return len({norm(f) for f in fs if not triv(f)})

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
for r in range(4):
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
              [outsel[r][2 * k + neg] for r in range(4) for neg in (0, 1)])
# distinct functions (normalized tables are equal iff equal): forbid g_j == g_k
for j in range(s):
    for k in range(j + 1, s):
        d = [var() for _ in range(PTS)]
        for p in range(PTS):
            cl += [[-d[p], g[j][p], g[k][p]], [-d[p], -g[j][p], -g[k][p]]]
        cl.append(d)

import os
if os.environ.get('CONSTR'):
    # counterexample condition, constants and prefix literals only: under every substitution
    # (a0, b0) := (ca, cb), ca, cb in {0, 1, +-a1, +-b1}, the image contains all five nontrivial
    # two-variable classes over (a1, b1)
    pre = [inp[0], inp[2]]
    lits = [0, MASK] + pre + [q ^ MASK for q in pre]
    classes = set()
    for o in range(16):
        h = 0
        for x in range(PTS):
            h |= bit(o, 2 * bit(inp[0], x) + bit(inp[2], x)) << x
        if not triv(h): classes.add(norm(h))
    assert len(classes) == 5
    def sigma(x, ca, cb):
        y = x & ~0b1010
        return y | bit(ca, x) << 1 | bit(cb, x) << 3
    for ca in lits:
        for cb in lits:
            for h in classes:
                ch = []
                for k in range(s):
                    for neg in (0, 1):
                        v = var(); ch.append(v)
                        for x in range(PTS):
                            want = bit(h, x) ^ neg
                            gv = g[k][sigma(x, ca, cb)]
                            cl.append([-v, gv if want else -gv])
                cl.append(ch)
S = Solver(name='cadical153', bootstrap_with=cl)
def tts(m):
    return [sum(1 << p for p in range(PTS) if g[k][p] in m) for k in range(s)]

BOT = [inp[1], inp[3]]
def depends_bottom(t):
    for x in range(PTS):
        for i in (1, 3):
            if bit(t, x) != bit(t, x ^ (1 << i)): return True
    return False
def compose(f, ca, cb):
    out = 0
    for x in range(PTS):
        y = x & ~0b1010
        y |= bit(ca, x) << 1 | bit(cb, x) << 3
        out |= bit(f, y) << x
    return out
def kill(fam):
    pre = [inp[0], inp[2]]
    T = []
    wires = set(pre)
    changed = True
    indep = [f for f in fam if not depends_bottom(f)]
    while changed:
        changed = False
        for f in indep:
            if f in T: continue
            # derivable: f = op(u, v) for u, v in wires (any binary op)
            ws = list(wires)
            ok = False
            for u in ws:
                for v in ws:
                    for o in range(16):
                        h = 0
                        for x in range(PTS):
                            h |= bit(o, 2 * bit(u, x) + bit(v, x)) << x
                        if h == f: ok = True; break
                    if ok: break
                if ok: break
            if ok:
                T.append(f); wires.add(f); changed = True
    cands = {0, MASK} | set(pre) | {p ^ MASK for p in pre} | set(T) | {t ^ MASK for t in T}
    best, arg = -99, None
    n0 = N(fam)
    for ca in cands:
        for cb in cands:
            k = n0 - N([compose(f, ca, cb) for f in fam])
            if k > best: best, arg = k, (ca, cb)
    return best, len(T), arg

fams = 0; worst = None; hist = {}
while fams < MAXF and S.solve():
    m = set(l for l in S.get_model() if l > 0)
    fam = tts(m)
    fams += 1
    kb, nT, arg = kill(fam)
    hist[kb] = hist.get(kb, 0) + 1
    if worst is None or kb < worst[0]: worst = (kb, fam, nT, arg)
    if fams % 100 == 0: print('progress', fams, dict(sorted(hist.items())), flush=True)
    if kb <= 4: print("COUNTEREXAMPLE kill", kb, [hex(f) for f in fam], flush=True)
    # block family: some gate function outside fam
    fset = fam
    ins = []
    for k in range(s):
        ink = var(); ins.append(ink)
        for f in fset:
            # g_k == f  ->  ink
            S.add_clause([ink] + [(-g[k][p] if bit(f, p) else g[k][p]) for p in range(PTS)])
    S.add_clause([-x for x in ins])
print(f"s={s} families={fams} kill_hist={dict(sorted(hist.items()))} N(fam)={N(fam) if fams else None}")
if worst: print("worst kill", worst[0], "T size", worst[2], "family", [hex(f) for f in worst[1]], "subst", [hex(a) for a in worst[3]])
