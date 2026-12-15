import sys, glob, os, json
from phik2 import *
cells = [(3,2),(3,3),(4,2),(4,3)]
evs = {}
rows = []
root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
for fn in sorted(glob.glob(root + '/**/*.json', recursive=True)):
    try: c = load(fn)
    except Exception: continue
    if not c or (c['n'], c['w']) not in cells: continue
    ev = evs.setdefault((c['n'], c['w']), Ev2(c['n'], c['w']))
    try: r = ev.rls(c['gates'])
    except Exception as e: continue
    if r is None: continue
    rl, N = r
    rows.append(((c['n'], c['w']), max(rl), rl, N, os.path.relpath(fn, root)))
best = {}
for cell, m, rl, N, fn in rows:
    if cell not in best or (m, N) < best[cell][:2]: best[cell] = (m, N, rl, fn)
import collections
cnt = collections.Counter(r[0] for r in rows)
for cell in cells: print(cell, cnt[cell], best.get(cell))
json.dump(rows, open('phik2_survey_out.json', 'w'))
