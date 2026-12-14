"""T1: step-1 kill lemma.  For every circuit and every (t,c): kills(t:=c) >= |K| where
K = {A,O} + classes of F that are functions of (x,y) only (X,P,Q) + {g} (g = first non-symmetric gate, counted once).
Also report how often kills(t:=c) > |K| and the distribution of the slack."""
import sys, os, random, collections, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import tk, kf, func, analyze
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')

def sym_swap(c, cols, wire):
    w = c['w']; V = 2 * w; x, y = 0, w
    idx = np.arange(1 << V); bx = (idx >> (V - 1 - x)) & 1; by = (idx >> (V - 1 - y)) & 1
    sw = (idx & ~((1 << (V - 1 - x)) | (1 << (V - 1 - y)))) | (by << (V - 1 - x)) | (bx << (V - 1 - y))
    return bool(np.array_equal(cols[wire], cols[wire][sw]))

def check(c):
    cols = kf.evaluate(c); w = c['w']; V = 2 * w
    triv = kf.trivset(cols[:V])
    E = analyze.twovar_classes(c, cols)
    g = None
    for gi in range(len(c['gates'])):
        wi = V + gi
        if kf.norm(cols[wi]) in triv: continue
        if not sym_swap(c, cols, wi): g = wi; break
    gn = kf.norm(cols[g]); K = set(E); K.add(gn)
    op, ia, ib = c['gates'][g - V]
    ts = [t for t in (0, w) if t in (ia, ib)]
    if not ts:  # g reads a wire that is +-x/+-y only through trivial gates; fall back to both
        ts = [0, w]
    res = []
    for t in ts:
        for cc in (0, 1):
            k1 = tk.kills(c, cols, {t: ('c', cc)})
            res.append(k1 - len(K))
    return len(K), res

if __name__ == '__main__':
    circs = tk.load_json_circs(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json'))
    slack = collections.Counter(); bad = 0
    for c in circs:
        k, r = check(c)
        for s in r: slack[s] += 1
        bad += sum(1 for s in r if s < 0)
    print('min22: violations', bad, 'slack hist', sorted(slack.items()))
    for w in (2, 3, 4):
        for v in (0, 1):
            for ex in (0, 3, 8):
                for seed in range(8):
                    c = tk.ripple(w, v, random.Random(seed), ex)
                    k, r = check(c)
                    if min(r) < 0: print('VIOLATION', w, v, ex, seed, k, r); bad += 1
        c = tk.prefix_sorter(w); k, r = check(c)
        if min(r) < 0: print('VIOLATION prefix', w, k, r); bad += 1
    print('total violations', bad)
