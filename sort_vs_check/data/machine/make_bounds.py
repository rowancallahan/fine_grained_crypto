"""Combine proved lower bounds, prior data (../small_cases.json) and machine-constructed upper
bounds (best.jsonl, exact_*.jsonl) into bounds.json (same shape as small_cases.json) and results.md."""
import json, os, glob
HERE = os.path.dirname(os.path.abspath(__file__))
prior = {(d['n'], d['k']): d for d in json.load(open(os.path.join(HERE, '..', 'small_cases.json')))}
best = {}
for fn in ('best.jsonl', 'best_rs.jsonl'):
    if not os.path.exists(os.path.join(HERE, fn)): continue
    for l in open(os.path.join(HERE, fn)):
        d = json.loads(l); key = (d['kind'], d['n'], d['k'])
        if key not in best or d['size'] < best[key]['size']: best[key] = d
exact = {}
for fn in glob.glob(os.path.join(HERE, 'exact_*.jsonl')):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        exact.setdefault((d['kind'], d['n'], d['k']), []).append(d)


def L_formula(kind, n, k):
    if kind == 'check': return n * k - 1
    return max(2 * n * k + n - 3, n * k + 2 * n - 3)


rows, table = [], {}
cells = sorted({(n, k) for (_, n, k) in best}, key=lambda c: (c[1], c[0]))
for n, k in cells:
    row = {'n': n, 'k': k}
    for kind in ('check', 'sort'):
        p = prior.get((n, k))
        if p:                       # prior table is authoritative where it exists
            L, Lsrc = p[kind][0], 'prior'
        elif kind == 'sort' and k == 1:
            L, Lsrc = 3 * n - 4, 'Lean 3n-4'
        else:
            L, Lsrc = L_formula(kind, n, k), 'formula'
        U, Usrc = best[(kind, n, k)]['size'], 'machine'
        if p and p[kind][1] < U: U, Usrc = p[kind][1], 'prior'
        for e in exact.get((kind, n, k), []):
            if e['result'] == 'SAT' and e['s'] < U: U, Usrc = e['s'], 'machine-exact'
        # solver lower bound: all sizes L..s-1 UNSAT (no timeout)
        uns = {e['s'] for e in exact.get((kind, n, k), []) if e['result'] == 'UNSAT'}
        while L in uns and L < U: L += 1; Lsrc = 'SAT-UNSAT'
        status = 'exact' if L == U else 'open'
        row[kind] = [L, U]
        table[(kind, n, k)] = (L, U, Lsrc, Usrc, status, best[(kind, n, k)]['note'])
    rows.append(row)
json.dump(rows, open(os.path.join(HERE, 'bounds.json'), 'w'), indent=0)

md = ['# Machine-constructed upper bounds (constructed, not minimal)', '',
      'Cells outside the prior table use L = nk-1 (check), 3n-4 (sort, k = 1; Threshold52.lean), max(2nk+n-3, nk+2n-3) (sort, k >= 2).',
      'U = best verified circuit (machine programs + simplifier + SAT window resynthesis, or prior data,',
      'whichever is smaller). L = proved lower bound (sort: max(2nk+n-3, nk+2n-3); check: nk-1),',
      'or prior/solver value if larger. Circuits: `circuits/KIND_n_k.json`; verification exhaustive',
      'for nk <= 16, else random + structured tests (3000 random, 3000 sorted/reversed/duplicate inputs).', '']
for kind in ('check', 'sort'):
    md += [f'## {kind.upper()}', '', '| n | k | L | U | status | U source | construction |', '|---|---|---|---|---|---|---|']
    for n, k in cells:
        L, U, Ls, Us, st, note = table[(kind, n, k)]
        md.append(f'| {n} | {k} | {L} | {U} | {st} | {Us} | {note if Us.startswith("machine") else "(prior)"} |')
    md.append('')
md += ['## Exact-synthesis runs', '', '| kind | n | k | size | result | time (s) |', '|---|---|---|---|---|---|']
for key in sorted(exact):
    for e in sorted(exact[key], key=lambda e: e['s']):
        md.append(f"| {e['kind']} | {e['n']} | {e['k']} | {e['s']} | {e['result']} | {e['time']} |")
open(os.path.join(HERE, 'results_bounds.md'), 'w').write('\n'.join(md) + '\n')
print('\n'.join(md))
