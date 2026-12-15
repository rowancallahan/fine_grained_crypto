"""python3 summarize.py search.jsonl -> table of search results (gates dropped)"""
import json, sys
lb = lambda n, w: 2 * n * w + n - 4
rows = [json.loads(l) for l in open(sys.argv[1])]
rows.sort(key=lambda d: (d['n'], d['W'], d['mode'], d['start']))
print("(n,W) | start | mode | N_start->N | N(L0) | N(Hc0) N(Hc1) | D0 D1 | ov c0 both/L0/Hc/none | N-2lb(n,w) | 3(n-1) | iters")
for d in rows:
    o = d['ov0']
    print(f"({d['n']},{d['W']}) | {d['start']} | {d['mode']} | {d['N_start']}->{d['N']} | {d['N_L0']} | {d['N_H0']} {d['N_H1']} | {d['D0']} {d['D1']} | "
          f"{o['both']}/{o['onlyL0']}/{o['onlyHc']}/{o['neither']} | {d['N'] - 2 * lb(d['n'], d['W'] // 2)} | {3 * (d['n'] - 1)} | {d['iters']}")
