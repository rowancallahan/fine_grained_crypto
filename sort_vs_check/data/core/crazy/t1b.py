# structural (constant propagation + unary collapse + structural hashing) kill versus semantic class kill
import sys
from an import *
def struct_kill(n, gates, fix):
    val = {}
    for i in range(n):
        val[i] = ('c', fix[i]) if i in fix else ('w', i, 0)
    table = {}; dead = 0; kinds = Counter()
    for gi, (a, b, op) in enumerate(gates):
        g = n + gi
        f = {(0, 0): 0, (1, 0): op[0], (0, 1): op[1], (1, 1): op[2]}
        va, vb = val[a], val[b]
        def as_fn(v):  # returns (id or None, neg, const)
            return v
        # build truth table of gate in terms of underlying wires
        if va[0] == 'c' and vb[0] == 'c':
            val[g] = ('c', f[(va[1], vb[1])]); dead += 1; kinds['const'] += 1; continue
        if va[0] == 'c' or vb[0] == 'c':
            if va[0] == 'c': u = vb; t0, t1 = f[(va[1], 0)], f[(va[1], 1)]
            else: u = va; t0, t1 = f[(0, vb[1])], f[(1, vb[1])]
            # value as function of wire u's raw value x (before neg): raw = x^neg
            g0, g1 = (t0, t1) if u[2] == 0 else (t1, t0)
            if g0 == g1: val[g] = ('c', g0); kinds['const'] += 1
            else: val[g] = ('w', u[1], 0 if g1 == 1 else 1); kinds['copy'] += 1
            dead += 1; continue
        if va[1] == vb[1]:
            g0 = f[(0 ^ va[2], 0 ^ vb[2])]; g1 = f[(1 ^ va[2], 1 ^ vb[2])]
            if g0 == g1: val[g] = ('c', g0); kinds['const'] += 1
            else: val[g] = ('w', va[1], 0 if g1 == 1 else 1); kinds['copy'] += 1
            dead += 1; continue
        # two distinct wires: truth table over raw values (x,y)
        ia, ib = va[1], vb[1]
        tt = tuple(f[(x ^ va[2], y ^ vb[2])] for x in (0, 1) for y in (0, 1))
        if ia > ib: ia, ib = ib, ia; tt = (tt[0], tt[2], tt[1], tt[3])
        neg = 0
        if tt[0]: tt = tuple(1 - v for v in tt); neg = 1
        key = (ia, ib, tt)
        if key in table:
            val[g] = ('w', table[key], neg); dead += 1; kinds['hash'] += 1
        else:
            table[key] = g; val[g] = ('w', g, neg)
    return dead, kinds
for name in sys.argv[1].split(','):
    n, outs, res, st = load(name); w = n // 2; r = len(res[0][1])
    out = {}
    for nm, fix, sw in le_restrictions(w):
        c = Counter()
        for gates, f, oi in res:
            sem = r - len(residual_family(f, n, fix)[0]); sk, kinds = struct_kill(n, gates, fix)
            c[(sem, sk)] += 1
        out[nm] = sorted(c.items())
    print('==', name, len(res), 'families, size', r, ' (semantic class kill, structural kill of the stored wiring): count')
    for k, v in out.items(): print('  ', k, v)
    # best over restrictions
    c = Counter()
    for gates, f, oi in res:
        c[(max(r - len(residual_family(f, n, fix)[0]) for nm, fix, sw in le_restrictions(w)), max(struct_kill(n, gates, fix)[0] for nm, fix, sw in le_restrictions(w)))] += 1
    print('   best over restrictions (semantic, structural):', sorted(c.items()))
