import json
NS = range(2, 9); KS = [1, 2, 3, 4, 8]
COMP = {2: 1, 3: 3, 4: 5, 5: 9, 6: 12, 7: 16, 8: 19, 9: 25, 10: 29, 11: 35, 12: 39, 13: 45, 14: 51, 15: 56, 16: 60, 17: 71, 18: 77, 19: 85, 20: 91}  # n>8: best known          # optimal comparator counts
SAT = {  # (kind,n,k): (lower, upper) from SAT search; lower = last UNSAT + 1
    ('check',2,2): (5,5), ('check',3,1): (3,3), ('check',2,1): (1,1), ('check',4,1): (5,5), ('check',5,1): (7,7), ('check',2,3): (9,9), ('check',3,2): (8,10),
    ('sort',2,2): (9,9), ('sort',3,1): (6,6), ('sort',4,1): (10,10), ('sort',5,1): (11,16), ('sort',2,3): (11,18)}
MACH = {(kind, r['n'], r['k']): r[kind][1] for r in json.load(open('data/machine/bounds.json')) for kind in ('check', 'sort')}  # constructed, verified upper bounds
def SLO(n, k): return max(n*k + 2*n - (3 if n >= 3 else 4), 2*n*k + n - (3 if n >= 3 else 4), 4*k if n == 2 and k >= 2 else 0, 7*k - 1 if n == 3 else 0)
def CUP(n, k): return 5*n - 5 - n % 2 if k == 2 else (n-1)*(4*k-3) + (n-2)
def bounds(kind, n, k):
    if kind == 'check':
        lo, up = n*k - 1, CUP(n, k)        # essential inputs / Lean exists_checker_B2
    else:
        s2 = {1: 2, 2: 9}.get(k, 7*k - 3)
        lo, up = SLO(n, k), min(COMP[n]*s2, n*(n-1)//2*(8*k-3))             # Lean sorting_lower_bound_multibit / comparator network
    if (kind, n, k) in SAT: lo, up = max(lo, SAT[kind, n, k][0]), min(up, SAT[kind, n, k][1])
    up = min(up, MACH.get((kind, n, k), up))
    assert lo <= up, (kind, n, k, lo, up)
    return lo, up
rows = [dict(n=n, k=k, check=bounds('check', n, k), sort=bounds('sort', n, k)) for k in KS for n in NS]
json.dump(rows, open('data/small_cases.json', 'w'), indent=0)
COL = {'check': '#257de0', 'sort': '#f47230'}
W, H, L, B, T = 330, 270, 44, 44, 30
def panel(k, ns=NS, W=W):
    rs = [dict(n=n, k=k, check=bounds('check', n, k), sort=bounds('sort', n, k)) for n in ns]; ymax = max(r['sort'][1] for r in rs)
    X = lambda n, d: L + (n-2)*(W-L-16)/(len(ns)-1) + 8 + d; Y = lambda v: H - B - v*(H-B-T)/ymax
    s = f'<svg width="{W}" height="{H}" role="img"><text x="{L}" y="16" class="t">k = {k} bit{"s" if k>1 else ""}</text>'
    step = next(m*10**e for e in range(5) for m in (1, 2, 5) if m*10**e >= ymax/5)
    for v in range(0, ymax+1, step):
        s += f'<line x1="{L}" x2="{W-8}" y1="{Y(v)}" y2="{Y(v)}" class="g"/><text x="{L-6}" y="{Y(v)+4}" class="a" text-anchor="end">{v}</text>'
    for r in rs:
        s += f'<text x="{X(r["n"],0)}" y="{H-26}" class="a" text-anchor="middle">{r["n"]}</text>'
        for kind, d in (('check', -5), ('sort', 5)):
            lo, up = r[kind]; x = X(r['n'], d); tip = f'{kind.upper()} n={r["n"]} k={k}: ' + (f'exactly {lo}' if lo == up else f'between {lo} and {up}')
            s += f'<g><title>{tip}</title>'
            s += (f'<circle cx="{x}" cy="{Y(lo)}" r="5" fill="{COL[kind]}" stroke="#fff" stroke-width="2"/>' if lo == up else
                  f'<line x1="{x}" x2="{x}" y1="{Y(lo)}" y2="{Y(up)}" stroke="{COL[kind]}" stroke-width="4" stroke-linecap="round" opacity=".55"/>')
            s += '</g>'
    return s + f'<text x="{(W+L)/2}" y="{H-8}" class="a" text-anchor="middle">n (number of keys)</text></svg>'
cell = lambda b: f'<b>{b[0]}</b>' if b[0] == b[1] else f'{b[0]}–{b[1]}'
table = ''.join(f'<tr><td>{r["n"]}</td><td>{r["k"]}</td><td>{cell(r["check"])}</td><td>{cell(r["sort"])}</td></tr>' for r in rows)
def lean_margin(n, k): return SLO(n, k) - CUP(n, k)
def mcell(n, k):
    c, t = bounds('check', n, k), bounds('sort', n, k); m = t[0] - c[1]; lm = lean_margin(n, k)
    exact = c[0] == c[1] and t[0] == t[1]
    txt = (f'+{lm}' if lm > 0 else 'none') + (f' <span style="color:#666;font-weight:400">(measured {"" if exact else "≥ "}+{m})</span>' if m > lm and m > 0 else '')
    return f'<td style="{"font-weight:600" if lm > 0 else "color:#999"}">{txt}</td>'
margin = '<tr><th>n \\ k</th>' + ''.join(f'<th>{k}</th>' for k in (1, 2, 3, 4, 8)) + '</tr>' + ''.join(
    f'<tr><th>{n}</th>' + ''.join(mcell(n, k) for k in (1, 2, 3, 4, 8)) + '</tr>' for n in range(2, 9))
open('data/chart.html', 'w').write(f'''<!DOCTYPE html><meta charset="utf-8"><title>Sort vs check: gate counts</title>
<style>body{{font:14px system-ui;color:#191919;background:#f9f9f9;margin:24px;max-width:1040px}}svg{{background:#fff;margin:4px}}
.t{{font-weight:600;font-size:13px}}.a{{font-size:11px;fill:#666}}.g{{stroke:#e6e6e6}}td,th{{padding:2px 12px;text-align:right}}
.k{{display:inline-block;width:10px;height:10px;border-radius:5px;margin:0 4px 0 12px}}</style>
<h2>Gates needed to check vs sort n keys of k bits (all 2-input gates)</h2>
<p><span class="k" style="background:{COL['check']}"></span>check sortedness<span class="k" style="background:{COL['sort']}"></span>sort.
Dot = exact minimum. Bar = known range (lower bound to best circuit). Each panel has its own y scale. Hover for values.</p>
{''.join(panel(k) for k in KS)}
<h3>1-bit keys, n = 2 to 16</h3>{panel(1, range(2, 17), 1000)}
<h3>8-bit keys, n = 2 to 20</h3>{panel(8, range(2, 21), 1000)}
<p>Exact values and the tightened ends at (n,k) = (5,1), (2,3), (3,2) come from SAT search. Other lower ends: sort 2n·k+n−3 for n ≥ 3, 4k for n = 2, k ≥ 2 (Lean-proved),
check n·k−1 (Lean-proved). Other upper ends: check (n−1)(4k−3)+(n−2), and 5n−5 at k = 2 (Lean-proved);
sort = optimal comparator network × two-key sorter (7k−3 gates, 9 for k=2, 2 for k=1), by formula, not machine-checked; Lean-proved for all n, k: n(n−1)/2·(8k−3); Lean-checked circuits at (5,1)=16, (2,3)=18, (3,2)=27.</p>
<h3>Margin of safety: sort lower end minus check upper end (gates)</h3><p>Bold = proved in Lean: every sorter has at least that many more gates than a known checker. In brackets = larger gap measured by the solver at that size. “none” = the proved ranges overlap, so nothing is guaranteed there.</p><table>{margin}</table>
<details><summary>Table</summary><table><tr><th>n</th><th>k</th><th>check</th><th>sort</th></tr>{table}</table></details>''')
