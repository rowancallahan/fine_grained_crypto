# Own encoder (not reusing data/core/crazy). Adversary for the top-tie lemma.
# Circuit: n=2w inputs (a_j = var j, b_j = var w+j, j=0 is the top bit), r gates, normalized so that
# every node is 0 at row 0.  All gates distinct non-trivial classes (irredundant), all in the cone,
# last gate computes LE_w (up to complement).  For BOTH tie constants c: at least r-K gates remain
# alive (non-constant, not a literal, pairwise not equal/complementary) under a_0=b_0=c.
# usage: adv_tie.py w r K [cube spec "u,v" for first gate] [--cnf out.cnf]  (exit: 10 SAT, 20 UNSAT)
import sys, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

w, r, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
cube = None
mode = 'both'
for a in sys.argv[4:]:
    if a.startswith('cube='): cube = tuple(int(x) for x in a[5:].split(','))
    if a.startswith('mode='): mode = a[5:]   # both | c0 | c1
n = 2 * w; R = 1 << n
def bit(t, i): return (t >> i) & 1
def val(t, off): return sum(bit(t, off + j) << (w - 1 - j) for j in range(w))
LE = [1 if val(t, 0) <= val(t, w) else 0 for t in range(R)]
spec = [LE[t] ^ LE[0] for t in range(R)]
P = IDPool(); cl = []
N = n + r
def X(g, t):
    """literal or constant for node g at row t; returns ('c',b) or ('l',lit)"""
    if g < n: return ('c', bit(t, g))
    if t == 0: return ('c', 0)
    return ('l', P.id(('x', g, t)))
L = lambda g, u: P.id(('L', g, u)); Rr = lambda g, v: P.id(('R', g, v))
def eqc(lit, c): return lit if c else -lit
for g in range(n, N):
    us = list(range(g))
    cl.append([L(g, u) for u in us]); cl.append([Rr(g, v) for v in us])
    for u, v in itertools.combinations(us, 2): cl.append([-L(g, u), -L(g, v)]); cl.append([-Rr(g, u), -Rr(g, v)])
    for u in us:
        for v in us:
            if u >= v: cl.append([-L(g, u), -Rr(g, v)])
    f10, f01, f11 = (P.id(('f', g, k)) for k in range(3))
    for t in range(1, R):
        A, B, Y = P.id(('A', g, t)), P.id(('B', g, t)), P.id(('x', g, t))
        for u in us:
            x = X(u, t)
            if x[0] == 'c':
                cl.append([-L(g, u), eqc(A, x[1])]); cl.append([-Rr(g, u), eqc(B, x[1])])
            else:
                cl.extend([[-L(g, u), -A, x[1]], [-L(g, u), A, -x[1]], [-Rr(g, u), -B, x[1]], [-Rr(g, u), B, -x[1]]])
        for a_, b_, f in ((1, 0, f10), (0, 1, f01), (1, 1, f11)):
            pre = [-A if a_ else A, -B if b_ else B]
            cl.append(pre + [-f, Y]); cl.append(pre + [f, -Y])
        cl.append([A, B, -Y])
    # distinct / non-trivial on the full cube
for g in range(n, N):
    cl.append([P.id(('x', g, t)) for t in range(1, R)])  # non-constant (0 at row0)
def differ_agree(g, h, rows, tag, guard):
    """guard -> exists row in rows with x_g != x_h, and exists row with x_g == x_h"""
    ds, es = [], []
    for t in rows:
        a, b = X(g, t), X(h, t)
        d, e = P.id((tag, 'd', g, h, t)), P.id((tag, 'e', g, h, t))
        if a[0] == 'c' and b[0] == 'c':
            if a[1] != b[1]: ds.append(d); cl.append([d]); cl.append([-e])
            else: es.append(e); cl.append([e]); cl.append([-d])
            continue
        if a[0] == 'c': a, b = b, a
        if b[0] == 'c':  # a literal, b const
            cl.append([-d, eqc(a[1], 1 - b[1])]); cl.append([-e, eqc(a[1], b[1])])
        else:
            la, lb = a[1], b[1]
            cl.extend([[-d, la, lb], [-d, -la, -lb], [-e, la, -lb], [-e, -la, lb]])
        ds.append(d); es.append(e)
    cl.append([-x for x in guard] + ds); cl.append([-x for x in guard] + es)
allrows = list(range(R))
for g in range(n, N):
    for h in range(g):
        differ_agree(g, h, allrows, 'full', [])
# cone: every non-last gate used later
for g in range(n, N - 1):
    cl.append([L(h, g) for h in range(g + 1, N)] + [Rr(h, g) for h in range(g + 1, N)])
# output
for t in range(1, R):
    cl.append([eqc(P.id(('x', N - 1, t)), spec[t])])
# symmetry: adjacent independent gates ordered lexicographically by (L,R)
pairs = [(u, v) for u in range(N) for v in range(u + 1, N)]
for g in range(n, N - 1):
    h = g + 1
    for (u, v) in pairs:
        if v >= g: continue
        for (u2, v2) in pairs:
            if v2 >= g or (u2, v2) >= (u, v): continue
            cl.append([-L(g, u), -Rr(g, v), -L(h, u2), -Rr(h, v2)])
# flip symmetry (a_j <-> b_j with all inputs complemented preserves LE and swaps the two tie constants):
# WLOG total fan-out of the a-variables >= total fan-out of the b-variables.
def unary(lits):
    """returns list o[0..k-1], o[i] <-> (sum >= i+1), via a totalizer with both directions"""
    if len(lits) == 1: return [lits[0]]
    h = len(lits) // 2
    A, B = unary(lits[:h]), unary(lits[h:])
    k = len(A) + len(B); O = [P.id(('u', id(lits), i, len(lits), lits[0], lits[-1])) for i in range(k)]
    for i in range(len(A) + 1):
        for j in range(len(B) + 1):
            if i + j >= 1:
                cl.append(([-A[i - 1]] if i else []) + ([-B[j - 1]] if j else []) + [O[i + j - 1]])
            if i + j < k:
                cl.append(([A[i]] if i < len(A) else []) + ([B[j]] if j < len(B) else []) + [-O[i + j]])
    return O
def reads(g, x):
    r_ = P.id(('rd', g, x)); cl.append([-r_, L(g, x), Rr(g, x)]); cl.append([r_, -L(g, x)]); cl.append([r_, -Rr(g, x)]); return r_
fa = [reads(g, x) for x in range(w) for g in range(n, N) if True]
fb = [reads(g, x) for x in range(w, n) for g in range(n, N) if True]
Fa, Fb = unary(fa), unary(fb)
# sum(fa) >= sum(fb):  for each i, sum(fb) >= i  ->  sum(fa) >= i
if '--nosym' not in sys.argv:
    for i in range(len(Fb)):
        if i < len(Fa): cl.append([-Fb[i], Fa[i]])
        else: cl.append([-Fb[i]])
if 'fo1' in sys.argv:   # test cube: top variables each read by exactly one gate
    for x in (0, w):
        rds = [P.id(('rd', g, x)) for g in range(n, N)]
        for i in range(len(rds)):
            for j in range(i + 1, len(rds)): cl.append([-rds[i], -rds[j]])
# restrictions
for c in (0, 1):
    if mode != 'both' and mode != 'c%d' % c: continue
    fix = {0: c, w: c}
    D = [t for t in range(R) if all(bit(t, i) == vv for i, vv in fix.items())]
    free = [i for i in range(n) if i not in fix]
    al = {g: P.id(('alive', c, g)) for g in range(n, N)}
    for g in range(n, N):
        a = al[g]
        ones = [P.id(('x', g, t)) for t in D if t != 0]
        # nonconstant on D: some row 1 and some row 0 (row 0 value is 0 constant)
        if 0 in D:
            cl.append([-a] + ones)
        else:
            cl.append([-a] + ones); cl.append([-a] + [-x for x in ones])
        for i in free: differ_agree(g, i, D, ('lit', c), [a])
        for h in range(n, g): differ_agree(g, h, D, ('pr', c), [a, al[h]])
    # redundant direct clauses: a gate reading a tied variable collapses onto its other operand
    tied = list(fix.keys())
    for g in range(n, N):
        for tv in tied:
            for side, other_side in ((L, Rr), (Rr, L)):
                for o in range(g):
                    if o == tv: continue
                    if o < n:   # other operand an input (or the other tied var): restricted gate is trivial
                        cl.append([-side(g, tv), -other_side(g, o), -al[g]])
                    else:       # merges with its other operand
                        cl.append([-side(g, tv), -other_side(g, o), -al[g], -al[o]])
    ce = CardEnc.atleast(lits=list(al.values()), bound=r - K, vpool=P, encoding=EncType.seqcounter)
    cl.extend(ce.clauses)
assum = []
for a in sys.argv[4:]:
    if a.startswith('fix='):   # fix=u,v,ops;u,v,ops;...  first gates in order (ops = 3 bits f10 f01 f11 or * )
        for k, spec_ in enumerate(a[4:].split(';')):
            u, v, o = spec_.split(',')
            g = n + k
            assum += [L(g, int(u)), Rr(g, int(v))]
            if o != '*': assum += [(1 if b == '1' else -1) * P.id(('f', g, kk)) for kk, b in enumerate(o)]
if cube:
    u, v = cube[:2]
    assum = [L(n, u), Rr(n, v)]
    if len(cube) > 2:
        assum += [(1 if b else -1) * P.id(('f', n, k)) for k, b in enumerate(cube[2:5])]
    if len(cube) > 5:   # second gate cube: u2,v2
        assum += [L(n + 1, cube[5]), Rr(n + 1, cube[6])]
if '--cnf' in sys.argv:
    from pysat.formula import CNF
    CNF(from_clauses=cl).to_file(sys.argv[sys.argv.index('--cnf') + 1]); sys.exit(0)
import os, time, select, signal, json
from pysat.solvers import Solver
s = Solver(name=os.environ.get("SOLVER","cadical153"), bootstrap_with=cl)
def decode(m):
    m = set(x for x in m if x > 0); gates = []
    for g in range(n, N):
        u = [u for u in range(g) if L(g, u) in m][0]; v = [v for v in range(g) if Rr(g, v) in m][0]
        f = tuple(1 if P.id(('f', g, k)) in m else 0 for k in range(3))
        gates.append((u, v, f))
    return gates
def assume_of(prefix):
    a = []
    for k, (u, v, o) in enumerate(prefix):
        g = n + k
        a += [L(g, u), Rr(g, v)]
        if o != '*': a += [(1 if b == '1' else -1) * P.id(('f', g, kk)) for kk, b in enumerate(o)]
    return a
if 'adaptive' in sys.argv:
    TL = float([a for a in sys.argv if a.startswith('tl=')][0][3:]) if any(a.startswith('tl=') for a in sys.argv) else 25
    NW = int(os.environ.get('NW', '4'))
    logf = open(os.environ.get('LOG', 'adaptive_w%d_r%d_K%d.jsonl' % (w, r, K)), 'a')
    stack = [[(u, v, '*')] for u in range(n) for v in range(u + 1, n)][::-1]   # first-gate prefixes
    if os.environ.get('RESUME'):   # resume from a saved open-cube list (same order as saved: stack then active)
        stack = [[tuple(c) for c in p] for p in json.load(open(os.environ['RESUME']))]
    BUDGET = float(os.environ.get('BUDGET', '1e9'))
    active = {}    # pid -> (prefix, start, rfd)
    nunsat = nto = 0; found = None; t00 = time.time()
    def launch(prefix):
        rfd, wfd = os.pipe(); pid = os.fork()
        if pid == 0:
            os.close(rfd)
            ok = s.solve(assumptions=assume_of(prefix))
            msg = json.dumps({'sat': True, 'gates': decode(s.get_model())}) if ok else json.dumps({'sat': False})
            os.write(wfd, msg.encode()); os._exit(0)
        os.close(wfd); active[pid] = (prefix, time.time(), rfd)
    def split(prefix):
        if len(prefix) == r:  # all gates fixed and still timeout: should not happen
            return [prefix]
        if prefix and prefix[-1][2] == '*':
            u, v, _ = prefix[-1]
            return [prefix[:-1] + [(u, v, o)] for o in ('000','001','010','011','100','101','110','111')]
        g = n + len(prefix)
        return [prefix + [(u, v, '*')] for u in range(g) for v in range(u + 1, g)]
    while (stack or active) and found is None and time.time() - t00 < BUDGET:
        while stack and len(active) < NW: launch(stack.pop())
        rl = select.select([a[2] for a in active.values()], [], [], 0.3)[0]
        for pid, (prefix, st, rfd) in list(active.items()):
            if rfd in rl:
                data = b''
                while True:
                    ch = os.read(rfd, 65536)
                    if not ch: break
                    data += ch
                os.close(rfd); os.waitpid(pid, 0); del active[pid]
                res = json.loads(data)
                if res['sat']:
                    found = res['gates']; logf.write(json.dumps({'cube': prefix, 'res': 'SAT', 'gates': found}) + '\n')
                else:
                    nunsat += 1; logf.write(json.dumps({'cube': prefix, 'res': 'UNSAT', 't': round(time.time() - st, 2)}) + '\n')
            elif time.time() - st > TL:
                os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0); os.close(rfd); del active[pid]
                nto += 1; stack.extend(reversed(split(prefix)))
        logf.flush()
    for pid in list(active): os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0)
    openp = [p for p in stack] + [a[0] for a in active.values()]
    json.dump(openp, open(os.environ.get('LOG', 'x') + '.open.json', 'w'))
    print('ADAPTIVE w=%d r=%d K=%d: %s  unsat_cubes=%d splits=%d open_cubes=%d time=%.0fs' % (w, r, K, 'SAT' if found else ('UNSAT' if not openp else 'INCOMPLETE'), nunsat, nto, len(openp), time.time() - t00))
    if found: print('GATES', found)
    sys.exit(10 if found else (20 if not openp else 30))
ok = s.solve(assumptions=assum)
if not ok:
    print('UNSAT w=%d r=%d K=%d cube=%s mode=%s' % (w, r, K, cube, mode)); sys.exit(20)
print('SAT w=%d r=%d K=%d cube=%s mode=%s' % (w, r, K, cube, mode)); print('GATES', decode(s.get_model())); sys.exit(10)
