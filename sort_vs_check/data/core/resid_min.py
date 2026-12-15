"""Exact minimum number of 2-input gates (= classes) for the D1-residual at first difference p, with
t = w-p-1 free low bits per key.  Residual R_t: keys x=(0,x1..xt), y=(1,y1..yt), z=(z0,z1..zt);
outputs: the three sorted keys, restricted to bits that are non-trivial (all 3(t+1) bits are given;
trivial ones are matched by free input literals).  usage: resid_min.py t kmin kmax
SAT (CaDiCaL), outputs may be complemented, inputs selectable as output wires."""
import sys, itertools, time
from pysat.solvers import Cadical153
t = int(sys.argv[1]); kmin = int(sys.argv[2]); kmax = int(sys.argv[3])
nv = 1 + 3*t  # z0, x1..xt, y1..yt, z1..zt
def keyval(bits): return int(''.join(map(str, bits)), 2)
rows = list(itertools.product((0, 1), repeat=nv))
def outs(r):
    z0 = r[0]; x = (0,)+r[1:1+t]; y = (1,)+r[1+t:1+2*t]; z = (z0,)+r[1+2*t:]
    ks = sorted([x, y, z])      # tuple order = numeric order for equal length
    return [b for k in ks for b in k]
OUT = [outs(r) for r in rows]
nout = 3*(t+1); R = len(rows)
def solve(k):
    s = Cadical153(); cnt = [0]
    def new(): cnt[0] += 1; return cnt[0]
    NI = nv; W = NI+k
    val = {(w, ri): new() for w in range(W) for ri in range(R)}
    for w in range(NI):
        for ri, r in enumerate(rows): s.add_clause([val[(w, ri)] if r[w] else -val[(w, ri)]])
    tt = {g: [new() for _ in range(4)] for g in range(NI, W)}
    for g in range(NI, W):
        sel = {(a, b): new() for a in range(g) for b in range(a+1, g)}
        s.add_clause(list(sel.values()))
        for (a, b), v in sel.items():
            for ri in range(R):
                for x in (0, 1):
                    for y in (0, 1):
                        base = [-v, (-val[(a, ri)] if x else val[(a, ri)]), (-val[(b, ri)] if y else val[(b, ri)])]
                        s.add_clause(base+[-val[(g, ri)], tt[g][2*x+y]]); s.add_clause(base+[val[(g, ri)], -tt[g][2*x+y]])
        # nondegenerate-ish: not needed
    for o in range(nout):
        # constant outputs allowed: bit 0 of first key... handle by const wires? use sign choice + sel; add const via check below
        const = {OUT[ri][o] for ri in range(R)}
        if len(const) == 1: continue
        sel = [new() for _ in range(W)]; sg = [new() for _ in range(W)]
        s.add_clause(sel)
        for w in range(W):
            for ri in range(R):
                tg = OUT[ri][o]
                s.add_clause([-sel[w], -sg[w], val[(w, ri)] if not tg else -val[(w, ri)]])  # sg=1: complemented
                s.add_clause([-sel[w], sg[w], val[(w, ri)] if tg else -val[(w, ri)]])
    return s.solve()
for k in range(kmin, kmax+1):
    t0 = time.time(); ok = solve(k); print('t=', t, 'gates k=', k, 'SAT' if ok else 'UNSAT', round(time.time()-t0, 1), flush=True)
    if ok: break
