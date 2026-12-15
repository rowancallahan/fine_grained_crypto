"""Raise kill(top_i:=0) of a blockzero sorter from 2 to exactly 3 by adding one gate that becomes trivial
under top_i:=0, keeping every single top fixing (3 tops x 2 constants) at kill <= 3.
usage: python3 raise.py in.json out.json"""
import sys, os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cell33'))
import thinmask as tm

def kills(ctx, S, tops):
    N0 = tm.Ncls(ctx, S)
    return {(t, c): N0 - tm.Ncls(ctx, tm.image(ctx, S, [(t, c)])) for t in tops for c in (0, 1)}

def main(inp, out):
    c = tm.load(inp); V = c['n'] * c['w']; ctx = tm.Ctx(V)
    import kf
    cols = kf.evaluate(c)
    G = [np.array(t, np.uint8) for t in cols[V:]]
    S = list({g.tobytes(): g for g in G}.values())
    tops = [k * c['w'] for k in range(3)]
    base = kills(ctx, S, tops)
    print('base kills', base)
    OPS = [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)]
    cand = []
    for ti in tops:
        if base[(ti, 0)] != 2: continue
        for wi in range(len(cols)):
            if wi == ti: continue
            for op in OPS:
                g = np.zeros(1 << V, np.uint8)
                A, B = cols[ti], cols[wi]
                for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
                    if op[k]: g |= ((A == p) & (B == q)).astype(np.uint8)
                if ctx.isTriv(g) or not ctx.isTriv(g[ctx.sub(ti, 0)]): continue
                if ctx.nm(g) in {ctx.nm(f) for f in S}: continue
                S1 = S + [g]
                k1 = kills(ctx, S1, tops)
                if k1[(ti, 0)] == 3 and max(k1.values()) <= 3:
                    cand.append((ti, wi, op, k1)); break
            if cand: break
        if cand: break
    if not cand: print('NOT FOUND'); return
    ti, wi, op, k1 = cand[0]
    print('add gate op', op, 'inputs', ti, wi, 'kills', k1)
    c2 = dict(n=c['n'], w=c['w'], gates=[list(map(list, [g[0]]))[0:1] and [list(g[0]), g[1], g[2]] for g in c['gates']] + [[list(op), ti, wi]],
              outputs=c['outputs'])
    json.dump(c2, open(out, 'w'))

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
