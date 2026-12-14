"""Cross-check Z-item kills against the independent checker keyfix/verify_sl.py (own tables, own variable convention: var v = bit v of index)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'keyfix'))
import lm, kf, verify_sl as vs
for n, wp in [(3, 2), (4, 2), (3, 3)]:
    ctx = lm.Ctx(n, wp)
    for st in ('xor', 'mux'):
        c = lm.network_circuit(n, wp, kf.NETS[n], st)
        r = ctx.report(c)
        V, S, FULL, var, wires, ok = vs.tables(c)
        assert ok
        N0 = vs.count(wires[V:], var, S, FULL)
        mine = {it['name']: k for it, k in zip(ctx.items, r['ks']) if it['type'] == 'Z'}
        for it in ctx.items:
            if it['type'] != 'Z': continue
            fixed = {v: s[1] for v, s in it['rho'].items()}
            g, free, S2, F2 = vs.restricted(c, fixed, var, wires, V)
            N1 = vs.count(g, free, S2, F2)
            assert N0 == r['N'] and N0 - N1 == mine[it['name']], (n, wp, st, it['name'], N0 - N1, mine[it['name']])
        print(n, wp, st, 'Z kills agree with verify_sl', mine)
