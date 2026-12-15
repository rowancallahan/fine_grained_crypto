"""Gate-level typing (same rule, j' = min support position; T only for the circuit's layer-0 output classes) + cone/fanout table."""
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, layerclass_lib as L
def anf(ctx, f):
    V = ctx.V; n = len(f); a = f.copy().astype(np.uint8)
    for i in range(V):
        sh = V - 1 - i
        for r in range(n):
            if (r >> sh) & 1: a[r] ^= a[r ^ (1 << sh)]
    names = ['a%d' % i for i in range(ctx.w)] + ['b%d' % i for i in range(ctx.w)]
    terms = []
    for r in range(n):
        if a[r]:
            vs = [names[v] for v in range(V) if (r >> (V - 1 - v)) & 1]
            terms.append('*'.join(vs) if vs else '1')
    return ' ^ '.join(terms) if terms else '0'
def report(name, w, gates, outs=None):
    ctx = L.Ctx(w); V = ctx.V; cols = L.evaluate(ctx, gates); outs = outs or L.find_outputs(ctx, cols)
    on = {L.norm(cols[o]): k for k, o in enumerate(outs)}
    cn = L.cones(gates, V)
    top = {L.norm(cols[outs[0]]), L.norm(cols[outs[w]])}
    low = {L.norm(cols[o]) for k, o in enumerate(outs) if k % w != 0}
    oname = lambda k: ('min%d' % k) if k < w else ('max%d' % (k - w))
    # flag classes
    st = ctx.st[(0, w - 1)]; flags = {L.norm((st == 1).astype(np.uint8)): 'gt', L.norm((st == 2).astype(np.uint8)): 'lt'}
    print('\n###', name, 'w=%d' % w, 'gates', len(gates))
    types = []
    for i, f in enumerate(cols[V:]):
        n = L.norm(f); P = ctx.support(f)
        if not P: types.append(('const', '')); continue
        j = min(P); ty, sub = L.classify(ctx, f, j, top if j == 0 else set(), low if j == 0 else set())
        if j > 0 and sub == 'Mout': sub = 'Mx'
        types.append((ty, sub))
    users = {i: [k for k, (a, b, op) in enumerate(gates) if V + i in (a, b)] for i in range(len(gates))}
    for i, f in enumerate(cols[V:]):
        n = L.norm(f)
        inouts = [oname(k) for k, o in enumerate(outs) if i in cn[o - V]] if True else []
        isout = [oname(k) for k, o in enumerate(outs) if o == V + i]
        print('g%-2d %-4s %-5s in(%s,%s) fan->%s  out=%s %s flag=%s | %s | cone-of: %s' % (i, types[i][0], types[i][1], gates[i][0] if gates[i][0] < V else 'g%d' % (gates[i][0] - V), gates[i][1] if gates[i][1] < V else 'g%d' % (gates[i][1] - V), ['g%d' % u for u in users[i]], isout, '', flags.get(n, '-'), anf(ctx, f), inouts))
if __name__ == '__main__':
    AND=(0,0,0,1);OR=(0,1,1,1);XOR=(0,1,1,0);ANDN=(0,0,1,0);NOR=(1,0,0,0);XNOR=(1,0,0,1)
    # sort22 from SmallCases.lean (inputs a0,a1,b0,b1 = 0,1,2,3).  gate: (A,B,op) ; g! = !g
    s22 = [(0,2,OR),(1,3,XOR),(0,4,XOR),(1,5,ANDN),(2,5,ANDN),(0,8,XOR),(3,9,ANDN),(7,10,OR),(5,11,XOR)]
    # wires: gate k = wire 4+k.  Lean gates: g0=a0|b0, g1=a1^b1, g2=a0^g0, g3=a1&!g2, g4=b0&!g2, g5=a0^g4, g6=b1&!g5, g7=g3|g6, g8=g1^g7
    s22 = [(0,2,OR),(1,3,XOR),(0,4,XOR),(1,6,ANDN),(2,6,ANDN),(0,8,XOR),(3,9,ANDN),(7,10,OR),(5,11,XOR)]
    outs = [8, 12, 4, 11]
    report('sort22 (SmallCases.lean)', 2, s22, outs)
    import glob
    S = '/tmp/claude-0/s/747635350021/scratchpad/'
    d = json.load(open(S + 'main/sort_vs_check/data/doubling/sort2_msb.json'))
    for w in ('3',):
        c = d[w]; report('sort2_msb 17-gate (data/doubling/sort2_msb.json)', 3, [(a, b, tuple(op)) for a, b, op in c['gates']], c['outputs'])
    d = json.load(open(S + 'mm/sort_vs_check/data/machine/circuits/sort_2_3.json'))
    report('machine sort_2_3.json (%d gates)' % len(d['gates']), 3, [(a, b, tuple(op)) for a, b, op in d['gates']], d['outputs'])
