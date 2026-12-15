"""Four8 residual (w=0) with constraints on how t (input 0) is read. Reuses chain_sat.py's encoding
(nondegenerate normal gates, every gate read or an output, canonical order; N = gates).
usage: xor_read_sat.py MODE G   MODE: some = some XOR t-reader with t-independent other operand
                                      all  = every t-reader is XOR-type
                                     first = the first t-reader is XOR-type (later ones free)
                                     none  = no constraint (sanity: 8 SAT, 7 UNSAT)"""
import sys, os, time
MODE, G = sys.argv[1], int(sys.argv[2])
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, '..', 'chain27', 'chain_sat.py')).read().split('t0=time.time()')[0]
sys.argv = ['chain_sat.py', 'V1', str(G)]
exec(src)
def isxor(x):   # normal gate f(0,0)=0, XOR pattern [0,1,1,0]
    return [V('f', x, 0, 1), V('f', x, 1, 0), -V('f', x, 1, 1)]
rd = {}
for g in range(G):
    x = NI + g
    rd[x] = V('rd', x)                       # rd[x] <-> gate x reads t
    rt = [V('s', x, 0, c) for (a, c) in pairs[x] if a == 0]
    cl.append([-rd[x]] + rt)
    for v in rt: cl.append([-v, rd[x]])
for g in range(G):
    x = NI + g
    prev = [rd[NI + h] for h in range(g)]
    for lit in isxor(x):
        if MODE == 'all': cl.append([-rd[x], lit])
        elif MODE == 'first': cl.append([-rd[x]] + prev + [lit])
if MODE == 'some':   # some XOR t-reader whose other operand does not depend on t (order-free)
    dep = {i: (V('T') if i == 0 else None) for i in range(NI)}
    cl.append([V('T')])
    for i in range(1, NI): dep[i] = V('F'); cl.append([-V('F')])
    for g in range(G):
        x = NI + g; dep[x] = V('dep', x)
        for (a, c) in pairs[x]:
            sv = V('s', x, a, c)
            cl.append([-sv, -dep[a], dep[x]]); cl.append([-sv, -dep[c], dep[x]])
            cl.append([-sv, dep[a], dep[c], -dep[x]])
    xr = []
    for g in range(G):
        x = NI + g
        for (a, c) in pairs[x]:
            if a != 0: continue
            v = V('xr', x, c); xr.append(v)
            cl.append([-v, V('s', x, 0, c)]); cl.append([-v, -dep[c]])
            for lit in isxor(x): cl.append([-v, lit])
    cl.append(xr)
t0 = time.time(); s = Cadical153(bootstrap_with=cl); res = s.solve()
print(MODE, 'G=', G, 'SAT' if res else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
if res:
    m = set(v for v in s.get_model() if v > 0)
    for g in range(G):
        x = NI + g; ac = [p for p in pairs[x] if V('s', x, *p) in m][0]
        print(' g', x, ac, [int(V('f', x, p, q) in m) for p in (0, 1) for q in (0, 1)])
    print(' outs', [[(x, p) for x in range(nodes) for p in (0, 1) if V('o', o, x, p) in m][0] for o in range(NO)])
