"""Two-column kills for 3-key sorter families (wp=3, also wp=2 as a sanity). For each sorter family and each pair of
consecutive columns (j,j+1) and constants (c0,c1): kill of fixing both columns; also the first column's kill, and the second-step
kill (two-col minus one-col).  usage: python3 pairstep.py"""
import sys, os, time
import c33
t0 = time.time()
files = c33.fam_files()
agg = {}
rows = []
for f in files:
    if time.time() - t0 > 100: print('TIMEOUT'); break
    try: F = c33.Fam(c33.load(f))
    except Exception: continue
    if not F.is_sorter: continue
    wp = F.wp
    if wp < 2: continue
    rel = os.path.relpath(f, os.path.join(c33.HERE, '..'))
    for j in range(wp - 1):
        for c0 in (0, 1):
            for c1 in (0, 1):
                rho = {v: c0 for v in F.lay(j)}
                k1, _, _ = c33.kill_rho(F, rho)
                rho2 = dict(rho); rho2.update({v: c1 for v in F.lay(j + 1)})
                k2, _, _ = c33.kill_rho(F, rho2)
                rows.append((wp, j, c0, c1, k1, k2 - k1, k2, rel))
import collections
for wp in (2, 3):
    R = [r for r in rows if r[0] == wp]
    if not R: continue
    print('wp', wp, 'sorter families', len({r[-1] for r in R}), 'instances', len(R))
    print('  min two-col kill', min(R, key=lambda r: r[6]))
    print('  min first-col kill', min(R, key=lambda r: r[4]))
    print('  min second-step kill', min(R, key=lambda r: r[5]))
    # best over choices of (j,c0,c1) per family, min over families
    per = collections.defaultdict(list)
    for r in R: per[r[-1]].append(r)
    best = {k: max(v, key=lambda r: r[6]) for k, v in per.items()}
    m = min(best.values(), key=lambda r: r[6]); print('  min over families of BEST two-col kill', m)
    # when first-col kill is the small one (<= 20): second-step
    small = sorted(R, key=lambda r: r[4])[:5]
    print('  5 smallest first-col kills:', [(r[4], r[5], r[1]) for r in small])
    print('  min(k1+k2) with k1 <=min1+2:', min((r[6], r[4], r[5]) for r in R if r[4] <= min(x[4] for x in R) + 2))
print('time', round(time.time() - t0, 1))
