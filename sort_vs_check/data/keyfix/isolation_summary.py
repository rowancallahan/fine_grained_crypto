"""Per-cell summary of isolation_out.txt: min over families of (max over k,side) and of (min over k,side)."""
import re, sys, os
D = os.path.dirname(os.path.abspath(__file__))
cells = {}
for l in open(os.path.join(D, 'isolation_out.txt')):
    m = re.match(r'(\S+)\s+\((\d+),(\d+)\) N=\s*(\d+) \|\s*(\d+)\s+(\d+) \|\s*(\d+)\s+(\d+) \|', l)
    if not m: continue
    nm, n, w, N, mk, md, nk, nd = m.group(1), *map(int, m.groups()[1:])
    cells.setdefault((n, w), []).append((nm, N, mk, md, nk, nd))
print("cell  #fam | target 4w-2 / 4w+4n-10 | min_fam max_{k,s} kill (family) | min_fam max kdce | min_fam min_{k,s} kill | min_fam min kdce")
for (n, w), L in sorted(cells.items()):
    f = lambda i: min(L, key=lambda r: r[i])
    print(f"({n},{w}) {len(L):3d} | {4*w-2:2d} / {4*w+4*n-10:2d} | {f(2)[2]} ({f(2)[0].split('/')[-1]}) | {f(3)[3]} ({f(3)[0].split('/')[-1]}) | {f(4)[4]} ({f(4)[0].split('/')[-1]}) | {f(5)[5]} ({f(5)[0].split('/')[-1]})")
