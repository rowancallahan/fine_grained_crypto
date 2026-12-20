# adversarial search: r-gate SORT(3,w) circuit in which BOTH top ties kill <= K classes (adapted from ../crazy/adv.py)
import sys; sys.path.insert(0,'../crazy')
import sys, time
from an import *
from pysat.card import CardEnc
w, r, K, count, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
import common
mode = sys.argv[6] if len(sys.argv) > 6 else 'all'   # all | top | ties
name = sys.argv[7] if len(sys.argv) > 7 else None
n, outs = spec_sort(3, w)
RS = [('tie0_%d' % c, {0: c, 1: c, 2: c}, False) for c in (0, 1)]
def extra(P, X, cl, n, r):
    for nm, fix, sw in RS:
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
res, st = synth(n, r, outs, count=count, tlimit=tl, extra=extra, verbose=True)
print('adv LE_%d r=%d K=%d mode=%s: found %d status %s time %.1f' % (w, r, K, mode, len(res), st, time.time() - t0), flush=True)
for gates, f, oi in res[:3]:
    fam = common.family(evalc(n, gates)[n:], n); assert common.has_sort(fam, w)
    print(' example: classes', len(fam), 'top-tie kills', [len(fam) - len(rf) for rf in common.top_ties(fam, w)], gates, flush=True)
if name: common.save(name, [(gates, common.family(evalc(n, gates)[n:], n)) for gates, f, oi in res])
