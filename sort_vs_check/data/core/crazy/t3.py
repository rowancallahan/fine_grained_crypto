import sys
from an import *
name, w = sys.argv[1], int(sys.argv[2])
n, outs, res, st = load(name)
r = len(res[0][1]); print('==', name, 'families', len(res), 'size', r)
R = 1 << n
def rank(vecs):
    vecs = [v for v in vecs if v]; rk = 0; basis = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in basis: v ^= basis[h]
            else: basis[h] = v; rk += 1; break
    return rk
iv = invars(n); ONE = (1 << R) - 1
def coeffs(t, l):
    """f = f00 + a f10 + b f01 + ab f11 ; returns (f10,f01,f11) as tts on all n vars (indep of a_l,b_l)"""
    a, b = 2 * l, 2 * l + 1
    def cof(ca, cb):
        x = 0
        for rr in range(R):
            r2 = rr & ~(1 << a) & ~(1 << b) | (ca << a) | (cb << b)
            if (t >> r2) & 1: x |= 1 << rr
        return x
    c00, c10, c01, c11 = cof(0, 0), cof(1, 0), cof(0, 1), cof(1, 1)
    return c00 ^ c10, c00 ^ c01, c00 ^ c10 ^ c01 ^ c11
stats = {}
def add(k, v): stats.setdefault(k, Counter())[v] += 1
for gates, f, oi in res:
    f = sorted(f)
    nand = sum(1 for g in gates if g[2] != (1, 1, 0))
    add('n_AND_type_gates(wiring)', nand)
    grk = rank([ONE] + iv + f) - (n + 1)
    add('global GF2 rank of gates mod affine', grk)
    add('max ANF degree', max(deg(t, n) for t in f))
    add('sum ANF degree', sum(deg(t, n) for t in f))
    Q = []; R1 = []; R2 = []; D2 = []; D1 = []; NC = []
    for l in range(w):
        C = [coeffs(t, l) for t in f]
        # R1: span of all coefficient functions (mod constants)
        allc = [c for tr in C for c in tr]
        R1.append(rank([ONE] + allc) - 1)
        R2.append(rank(allc))
        NC.append(len(set(c for c in allc if c not in (0, ONE))))
        # Q: rank of triples
        sh = R
        trip = [tr[0] | (tr[1] << sh) | (tr[2] << (2 * sh)) for tr in C]
        ea = ONE; eb = ONE << sh
        Q.append(rank([ea, eb] + trip) - 2)
        D2.append(sum(1 for tr in C if tr[2]))
        D1.append(sum(1 for tr in C if not tr[2] and (tr[0] or tr[1])))
    for nm, v in (('Q_l triple rank mod inputs', Q), ('R1_l coeff span mod const', R1), ('R2_l coeff span', R2), ('NC_l distinct nonconst coeff fns', NC), ('D2_l gates deg2 in level', D2), ('D1_l gates deg1 in level', D1)):
        add(nm, tuple(v)); add(nm + ' SUM', sum(v)); add(nm + ' MIN over levels', min(v))
for k in stats:
    c = stats[k]
    items = sorted(c.items())
    if len(items) > 12: print(k, ': min', items[0], 'max', items[-1], 'distinct', len(items))
    else: print(k, ':', items)
