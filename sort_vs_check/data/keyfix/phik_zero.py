"""PhiLemmaK zero-side data: min over families of max over keys of rl_no, side 0^w only vs both sides, plus dual check.
Usage: python3 phik_zero.py   -> writes phik_zero_out.json, prints per-cell table."""
import os, json, collections
from phi import *

def rev(t, S):
    return int(format(t, '0%db' % S)[::-1], 2)

def dual(B):
    S = 1 << B['V']; V = B['V']
    D = dict(B); D['wires'] = B['wires'][:V] + [rev(t, S) for t in B['wires'][V:]]
    return D

def rls(B):
    I0 = base(B); n, w = B['n'], B['w']; z = []; o = []
    for k in range(n):
        for val, L in ((0, z), ((1 << w) - 1, o)):
            I1, M, fixed = restrict(B, k, val)
            L.append(rl_noout(B, I0, M, fixed)[0])
    return z, o

res = []
for fn in files():
    try: c = load(fn)
    except Exception: continue
    if not c or c['n'] < 2 or c['n'] * c['w'] > 12: continue
    B = build(c)
    if not exact_sorter(B): continue
    z, o = rls(B); Dd = dual(B)
    zd, od = rls(Dd)
    # dual outputs: same class set as sorter outputs? (exact_sorter on dual wires)
    res.append(dict(fn=os.path.relpath(fn, os.path.dirname(os.path.abspath(__file__))), n=c['n'], w=c['w'],
                    z=z, o=o, zd=zd, od=od, dual_ok=exact_sorter(Dd)))
json.dump(res, open('phik_zero_out.json', 'w'))
cells = collections.defaultdict(list)
for r in res: cells[(r['n'], r['w'])].append(r)
print("fams %d; dual maps 1-side to 0-side with equal rl (per key, same order): %s; dual still exact sorter: %s" % (
    len(res), all(r['zd'] == r['o'] and r['od'] == r['z'] for r in res), all(r['dual_ok'] for r in res)))
print("cell | #fam | minmax0 (fam) | minmax both (fam) | minmax0 over fams+duals | 4w-minmax0 | 4w-minmaxboth")
for (n, w), L in sorted(cells.items()):
    m0 = min(L, key=lambda r: max(r['z'])); mb = min(L, key=lambda r: max(r['z'] + r['o']))
    md = min(min(max(r['z']) for r in L), min(max(r['zd']) for r in L))
    print("(%d,%d) | %d | %d (%s) | %d (%s) | %d | %d | %d" % (n, w, len(L), max(m0['z']), m0['fn'], max(mb['z'] + mb['o']), mb['fn'], md,
          4*w - max(m0['z']), 4*w - max(mb['z'] + mb['o'])))

print("\nSmallest consistent K per w = max over cells of 4w - minmax  (n>=2 / n>=3 only)")
for w in sorted({k[1] for k in cells}):
    for nmin in (2, 3):
        row = []
        for name, f in (("0-side", lambda r: max(r['z'])), ("0-side fams+duals", lambda r: min(max(r['z']), max(r['zd']))),
                        ("both", lambda r: max(r['z'] + r['o']))):
            v = [4 * w - min(f(r) for r in L) for (n, ww), L in cells.items() if ww == w and n >= nmin]
            row.append("%s K>=%d" % (name, max(v)) if v else "%s -" % name)
        print("w=%d n>=%d: %s" % (w, nmin, "; ".join(row)))
