"""ranka_test: test averaging inequalities on ranka JSON."""
import json, sys, os
from collections import defaultdict
R = json.load(open(sys.argv[1] if len(sys.argv) > 1 else '/tmp/claude-0/s/485910380405/scratchpad/ranka12.json'))
g = defaultdict(list)
for r in R: g[r['n']].append(r)
for n in sorted(g):
    rs = g[n]; t = 4*n-6
    print(f"== n={n}  4n-6={t}  #{len(rs)}")
    # (A) avg over layers of mean_c rl  vs t
    worstA = min(rs, key=lambda r: sum(map(sum, r['rl']))/(2*r['w']))
    print("  min avg rl:", round(sum(map(sum, worstA['rl']))/(2*worstA['w']),2), worstA['name'], 'w=',worstA['w'])
    # (B) max rl >= t ?
    wB = min(rs, key=lambda r: max(map(max, r['rl'])))
    print("  min max rl:", max(map(max, wB['rl'])), wB['name'])
    # (C) sum rl vs 2D ; sum rl vs D
    for lab, f in (('sum/D', lambda r: sum(map(sum, r['rl']))/r['D']), ):
        a = min(rs, key=f); b = max(rs, key=f); print(f"  {lab} min {f(a):.2f} {a['name']} D={a['D']} w={a['w']}; max {f(b):.2f} {b['name']}")
    # (D) per-circuit: sum_j max_c rl vs D ; sum_j min_c rl vs D
    f = lambda r: sum(max(x) for x in r['rl'])/r['D']; a=min(rs,key=f); print(f"  sum_j max_c rl / D min {f(a):.2f} {a['name']} D={a['D']}")
    f = lambda r: sum(min(x) for x in r['rl'])/r['D']; a=min(rs,key=f); print(f"  sum_j min_c rl / D min {f(a):.2f} {a['name']} D={a['D']}")
    # (E) D vs (4n-6)w
    a = min(rs, key=lambda r: r['D']-t*r['w']); print(f"  min D-(4n-6)w = {a['D']-t*a['w']} {a['name']} D={a['D']} w={a['w']}")
    # (F) sum_{j,c} rl >= 2(D - c0)? compute min of sum - 2D
    a = min(rs, key=lambda r: sum(map(sum, r['rl']))-2*r['D']); print(f"  min sum_rl - 2D = {sum(map(sum,a['rl']))-2*a['D']} {a['name']} (D={a['D']},w={a['w']})")
    a = min(rs, key=lambda r: sum(max(x) for x in r['rl'])-r['D']); print(f"  min sum_j max_c rl - D = {sum(max(x) for x in a['rl'])-a['D']} {a['name']}")
    # (G) joint: ker of both c at layer j vs sum
    a = min(rs, key=lambda r: min(r['joint'][str(('both', j))] for j in range(r['w']))); 
    print("  joint both(j) (kernel of f vanishing on both Z(j,0),Z(j,1), minus 2n) min:", min(a['joint'][str(('both', j))] for j in range(a['w'])), a['name'])
    print("  all-layers joint kernel: min all0", min(r['joint']['all0'] for r in rs), "min all", min(r['joint']['all'] for r in rs))
