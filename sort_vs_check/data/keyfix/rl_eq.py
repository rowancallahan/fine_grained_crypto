"""Kernel structure of U_no -> U_no|rho: (a) rl_eq = rank of pairwise 'collision' elements (g xor h with g|rho = h|rho, up to complement/const)
(b) rl_adj = same but only gates g with a direct key-k input (partner = other input) with g,partner non-output; (c) rl true.
Usage: python3 rl_eq.py [VMAX]   (reads all stored families, n>=3)"""
import os, sys, collections
from phi import *
VMAX = int(os.environ.get('VMAX', 12))

def analyse2(B):
    n, w, V, FULL = B['n'], B['w'], B['V'], B['FULL']
    I0 = base(B); out = []
    cl = lambda t: min(t, t ^ FULL)
    gates = B['c']['gates']
    for k in range(n):
        for val in (0, (1 << w) - 1):
            I1, M, fixed = restrict(B, k, val)
            rl = rl_noout(B, I0, M, fixed)[0]
            keyv = [B['vt'][k * w + j] for j in range(w)]
            lit = [B['vt'][k*w+j] ^ (0 if (val >> (w-1-j)) & 1 else 0) for j in range(w)]
            aff = [FULL] + keyv
            r_aff = rank(aff)
            # members: constant 1, inputs, non-output classes
            members = [FULL] + B['vt'] + I0.nonout
            groups = collections.defaultdict(list)
            for t in members:
                r = t & M
                key = min(r, r ^ M)
                groups[key].append(t if r == key else t ^ FULL)  # aligned so restriction == key
            elems = []
            for key, L in groups.items():
                base_ = L[0]
                for t in L[1:]: elems.append(t ^ base_)
                if key == 0 and False: pass
            # const group: key==0 elements: members aligned to restrict to 0 are themselves in kernel
            # (already handled: L members all restrict to key=0, differences kernel; also each member itself is in kernel when key==0)
            if 0 in groups:
                elems += groups[0]
            r_eq = rank([x for x in aff] + elems) - r_aff
            # adjacency scheme: non-output gate g with a direct key-k input a and partner b (other input), both non-output (or inputs/const)
            outc = I0.outcls; adj = []
            for gi, (op, a, b) in enumerate(gates):
                g = B['wires'][V + gi]
                if cl(g) in outc or cl(g) in I0.triv: continue
                ins = [x for x in (a, b) if x >= 0]
                if not any(k * w <= x < (k + 1) * w for x in ins): continue
                gr = g & M
                parts = [0, FULL] + [B['wires'][x] for x in ins if not (k*w <= x < (k+1)*w)] + [B['wires'][x] ^ FULL for x in ins if not (k*w <= x < (k+1)*w)]
                for p in parts:
                    if (p ^ g) & M == 0:
                        # partner must be non-output
                        if p in (0, FULL) or cl(p) not in outc:
                            adj.append(g ^ p)
                        break
            r_adj = rank(aff + adj) - r_aff
            out.append((k, val, rl, r_eq, r_adj, len(adj)))
    return out

if __name__ == '__main__':
    root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
    cells = collections.defaultdict(list); viol = 0; tot = 0; eqne = 0
    for fn in files():
        try: c = load(fn)
        except Exception: continue
        if not c or c['n'] < 3 or c['n'] * c['w'] > VMAX: continue
        B = build(c)
        if not exact_sorter(B): continue
        rows = analyse2(B)
        for (k, v, rl, req, radj, nadj) in rows:
            tot += 1
            if req > rl or radj > rl: viol += 1
            if req != rl: eqne += 1
        best = max(rows, key=lambda r: r[2])
        cells[(c['n'], c['w'])].append((os.path.relpath(fn, root), max(r[2] for r in rows), max(r[3] for r in rows), max(r[4] for r in rows)))
    print('fixings', tot, 'violations(eq/adj > rl)', viol, 'rl_eq != rl', eqne)
    for cell, L in sorted(cells.items()):
        m = min(L, key=lambda x: x[1])
        print(cell, 'nfam', len(L), 'min over fams of max-over-fixings: rl', min(x[1] for x in L), 'rl_eq', min(x[2] for x in L), 'rl_adj', min(x[3] for x in L), '| lowest rl fam', m)
