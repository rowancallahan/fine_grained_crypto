# adversarial search: r-gate SORT(3,w) circuit in which BOTH top ties kill <= K classes (adapted from ../crazy/adv.py)
import sys; sys.path.insert(0,'../crazy'); sys.path.insert(0,'../weighted')
import sys, time
from an import *
from pysat.card import CardEnc
# usage: adv_prefix.py w r K0,K1,..(per tie, order (l,c) l-major) tl FIXSPEC
# FIXSPEC: comma list node:tt (row tables, zero-preserving) or '-'
w, r, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[4])
KS = [int(x) for x in sys.argv[3].split(',')]; count = 1
FIX = {} if sys.argv[5] == '-' else {int(a): int(b) for a, b in (p.split(':') for p in sys.argv[5].split(','))}
import common
n, outs = spec_sort(2, w)
RS = [('tie%d_%d' % (l, c), {2*l: c, 2*l+1: c}, False) for l in range(w) for c in (0, 1)]
def extra(P, X, cl, n, r):
    for ti, (nm, fix, sw) in enumerate(RS):
        K = KS[ti]
        D = [t for t in range(1 << n) if all(((t >> i) & 1) == v for i, v in fix.items())]
        free = [i for i in range(n) if i not in fix]
        def val(node, t):  # returns ('c',bool) or ('v',lit)
            if node < n: return ('c', bool((t >> node) & 1))
            if t == 0: return ('c', False)
            return ('v', X(node, t))
        def differ_somewhere(u, v, tag):
            """returns clause list forcing (under guard literals) u,v differ at some row in D; and agree at some row"""
            cd = []; ca = []; out = []
            for t in D:
                a, b = val(u, t), val(v, t)
                d = P.id(('df', nm, u, v, t)); e = P.id(('ag', nm, u, v, t))
                if a[0] == 'c' and b[0] == 'c':
                    if a[1] != b[1]: out.append([d]); out.append([-e])
                    else: out.append([-d]); out.append([e])
                elif a[0] == 'c' or b[0] == 'c':
                    c, x = (a[1], b[1]) if a[0] == 'c' else (b[1], a[1])
                    # d -> x != c ; e -> x == c
                    out.append([-d, -x if c else x]); out.append([-e, x if c else -x])
                else:
                    out.append([-d, a[1], b[1]]); out.append([-d, -a[1], -b[1]])
                    out.append([-e, a[1], -b[1]]); out.append([-e, -a[1], b[1]])
                cd.append(d); ca.append(e)
            return out, cd, ca
        al = [P.id(('alive', nm, g)) for g in range(n, n + r)]
        for g in range(n, n + r):
            a = al[g - n]
            # nonconstant on D
            ones = []; zeros = []
            for t in D:
                v = val(g, t)
                if v[0] == 'c':
                    if v[1]: ones.append(None)
                    else: zeros.append(None)
                else: ones.append(v[1]); zeros.append(-v[1])
            if None not in ones: cl.append([-a] + ones)
            if None not in zeros: cl.append([-a] + zeros)
            for i in free:
                o, cd, ca = differ_somewhere(g, i, 0); cl.extend(o); cl.append([-a] + cd); cl.append([-a] + ca)
            for h in range(g + 1, n + r):
                o, cd, ca = differ_somewhere(g, h, 0); cl.extend(o)
                cl.append([-a, -al[h - n]] + cd); cl.append([-a, -al[h - n]] + ca)
        ce = CardEnc.atleast(lits=al, bound=r - K, vpool=P)
        cl.extend(ce.clauses)
t0 = time.time()
res, st = synth(n, r, outs, count=count, tlimit=tl, extra=extra, verbose=True, fixed=FIX)
print('advprefix w=%d r=%d KS=%s fix=%s: found %d status %s time %.1f' % (w, r, KS, sys.argv[5], len(res), st, time.time() - t0), flush=True)
for gates, f, oi in res[:3]:
    from tk import fam_of, kills; fam = fam_of(gates, n)
    print(" example: classes", len(fam), "kills", kills(fam, w), gates, flush=True)
pass
