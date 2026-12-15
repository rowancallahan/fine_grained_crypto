"""Lemma-K degree/ANF data.  Usage: python3 lemmak_deg.py CELLS   (CELLS e.g. 3,2;3,3;4,2;w1)  writes lemmak_deg_out/<cell>.json"""
import sys, os, json
from phi import *

def anf(f, V, vt, NV):
    # Moebius transform on truth table (bit a = f(a))
    for v in range(V):
        f ^= (f & NV[v]) << (1 << v)
    return f

def monos(a, V):
    """list of monomial indices with coefficient 1"""
    out = []; 
    while a:
        h = a & -a; i = h.bit_length() - 1; out.append(i); a ^= h
    return out

def deg(f, V, NV):
    if f == 0: return -1
    a = anf(f, V, None, NV)
    return max(bin(m).count('1') for m in monos(a, V))

def subst(g, V, vt, NV, fixed):
    """g with variables fixed {v:bit} substituted, as table over full cube"""
    for v, b in fixed.items():
        s = 1 << v
        if b: h = g & vt[v]; g = h | (h >> s)
        else: h = g & NV[v]; g = h | (h << s)
    return g

def run(fn):
    c = load(fn); B = build(c); n, w, V = B['n'], B['w'], B['V']
    FULL = B['FULL']; vt = B['vt']; NV = [vt[v] ^ FULL for v in range(V)]
    I0 = base(B)
    aff = [FULL] + vt
    F = [min(f, f ^ FULL) for f in B['F']]
    NO = list(I0.nonout)
    degF = [deg(f, V, NV) for f in F]
    degNO = [deg(g, V, NV) for g in NO]
    anfF = [anf(f, V, None, NV) for f in F]
    rows = []
    for k in range(n):
        for val in (0, (1 << w) - 1):
            fixed = {k * w + j: (val >> (w - 1 - j)) & 1 for j in range(w)}
            I1, M, _ = restrict(B, k, val)
            rl, d0, d1 = rl_noout(B, I0, M, fixed)
            keyvars = set(fixed)
            dNO = [g ^ subst(g, V, vt, NV, fixed) for g in NO]
            dF = [f ^ subst(f, V, vt, NV, fixed) for f in F]
            degNOr = [deg(subst(g, V, vt, NV, fixed), V, NV) for g in NO]
            degFr = [deg(subst(f, V, vt, NV, fixed), V, NV) for f in F]
            ra = rank(aff)
            r_dNO = rank(aff + dNO) - ra
            r_dF = rank(aff + dF) - ra
            r_dAll = rank(aff + dNO + dF) - ra
            n_drop = sum(1 for a, b in zip(degNO, degNOr) if b < a)
            n_nonaff = sum(1 for d in dNO if rank(aff + [d]) - ra == 1)
            degdF = [deg(d, V, NV) for d in dF]
            n_dropF = sum(1 for a, b in zip(degF, degFr) if b < a)
            # cross-term matrices of outputs: coefficient of x_a x_b, a in key k, b outside
            rowsC = []; vecs = []
            for a_f in anfF:
                rowj = []
                for j in range(w):
                    a = k * w + j; r = 0
                    for b in range(V):
                        if b in keyvars: continue
                        if (a_f >> ((1 << a) | (1 << b))) & 1: r |= 1 << b
                    rowj.append(r)
                rowsC.append(rowj)
                vecs.append(sum(rr << (i * V) for i, rr in enumerate(rowj)))
            r_span = rank(vecs)                                   # dim span of cross matrices
            r_col = rank([x for rj in rowsC for x in rj])          # rank of stacked rows (w x outputs stacked)
            # horizontal concat: rank of w x (nout*V) matrix = rank of the w row vectors
            r_hor = rank([sum(rowsC[o][j] << (o * V) for o in range(len(F))) for j in range(w)])
            tot_rank = sum(rank(rj) for rj in rowsC)
            # degree>=3 key-k-dependent output count
            rows.append(dict(k=k, val=val, rl=rl, nout=len(F),
                dF_max=max(degdF), n_dropF=n_dropF, r_dNO=r_dNO, r_dF=r_dF, r_dAll=r_dAll,
                n_drop=n_drop, n_nonaff=n_nonaff, r_span=r_span, r_hor=r_hor, r_col=r_col, tot_rank=tot_rank,
                sch=max(degdF) - 1))
    return dict(fn=os.path.relpath(fn, os.path.dirname(os.path.abspath(__file__))), n=n, w=w, N=I0.N, Phi=I0.Phi, Rno=I0.Rno,
                degF=degF, maxdegNO=max(degNO) if degNO else 0, nNO=len(NO), nNOdeg_ge3=sum(1 for d in degNO if d >= 3),
                nNOdeg2=sum(1 for d in degNO if d == 2), rows=rows)

if __name__ == '__main__':
    cell = sys.argv[1]
    want = (lambda n, w: w == 1 and n >= 3) if cell == 'w1' else (lambda n, w, t=tuple(map(int, cell.split(','))): (n, w) == t)
    res = []
    for fn in files():
        try: c = load(fn)
        except Exception: continue
        if not c or c['n'] < 3 or c['n'] * c['w'] > 12 or not want(c['n'], c['w']): continue
        B = build(c)
        if not exact_sorter(B): continue
        res.append(run(fn))
    os.makedirs('lemmak_deg_out', exist_ok=True)
    json.dump(res, open('lemmak_deg_out/%s.json' % cell.replace(',', '_'), 'w'))
    print(cell, len(res), 'families')
