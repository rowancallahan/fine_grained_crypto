"""rankb_inter: intersection over all stored sorters (n,w) of span(1,inputs,all gate wires) vs span(1,inputs,outputs).
If equal, no function beyond outputs+inputs is forced into span(S) (linear sense, on the stored family set).  Also reports
the largest forced set among subfamilies (e.g. only the 'good' ones: machine best / natural)."""
import sys, os, numpy as np, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P, phi_run as R

def reduce_basis(vecs):
    b = {}
    for v in vecs:
        while v:
            h = v.bit_length(); x = b.get(h)
            if x is None: b[h] = v; break
            v ^= x
    return b
def inter(Ub, Wb, nbits):
    """intersection of spans given as bases (lists of ints) via Zassenhaus."""
    rows = [(u << nbits) | u for u in Ub] + [(w << nbits) for w in Wb]
    b = reduce_basis(rows)
    mask = (1 << nbits) - 1
    return [v & mask for h, v in b.items() if (v >> nbits) == 0]

def fam_spans(maxV):
    for name, d in R.fams(maxV):
        c = d if isinstance(d['gates'][0][2], tuple) else P.norm_circ(d)
        n, w = c['n'], c['w']
        if n * w > maxV: continue
        try:
            if not P.sort_ok(c): continue
        except Exception: continue
        cols, m, _ = P.evaluate(c); V = n * w; ai = P.asint
        one = ai(np.ones(1 << m, np.uint8))
        inp = [ai(cols[v]) for v in range(V)]
        outs = [ai(cols[o]) for o in c['outputs']]
        allg = [ai(cols[g]) for g in range(V, len(cols))]
        yield name, n, w, list(reduce_basis([one] + inp + allg).values()), list(reduce_basis([one] + inp + outs).values())

if __name__ == '__main__':
    maxV = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    acc = {}; cnt = collections.Counter()
    for name, n, w, Sb, Ob in fam_spans(maxV):
        nb = 1 << (n * w); key = (n, w)
        if key not in acc: acc[key] = [Sb, len(Ob), Ob]
        else: acc[key][0] = inter(acc[key][0], Sb, nb)
        cnt[key] += 1
    for key in sorted(acc):
        I, dO, Ob = acc[key]
        print(key, 'families', cnt[key], 'dim forced-intersection', len(I), 'dim span(1,in,out)', dO)
