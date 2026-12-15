"""strat4: which members share the pair (norm f00, norm f11)?  prints groups for a family, marks outputs/readers."""
import sys, os, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..'))
import numpy as np, tk, kf, peel
def groups(c):
    w = c['w']; V = 2 * w; R = 1 << V; cols = kf.evaluate(c); r = np.arange(R)
    triv = kf.trivset(cols[:V]); z0 = peel.zero_idx(w, [0]); z1 = r | (1 << (V - 1)) | (1 << (V - 1 - w))
    first = {}
    for gi, t in enumerate(cols[V:]):
        n = kf.norm(t)
        if n not in triv and n not in first: first[n] = (gi, t)
    outs = set(c['outputs']) if c.get('outputs') else set()
    G = collections.defaultdict(list)
    for n, (gi, t) in first.items():
        G[(kf.norm(t[z0]), kf.norm(t[z1]))].append(gi)
    return G, c, outs
if __name__ == '__main__':
    w = int(sys.argv[2]); nm = sys.argv[1]
    c = {'xor': tk.ripple(w, 0), 'mux': tk.ripple(w, 1), 'pre': tk.prefix_sorter(w)}[nm]
    G, c, outs = groups(c); V = 2 * w
    print('outputs gate idx:', sorted(o - V for o in outs))
    for k, v in G.items():
        if len(v) > 1: print(v, [('O' if g + V in outs else '-') for g in v], [(c['gates'][g][1:], c['gates'][g][0]) for g in v])
    print('N', sum(len(v) for v in G.values()), 'pairs', len(G))
