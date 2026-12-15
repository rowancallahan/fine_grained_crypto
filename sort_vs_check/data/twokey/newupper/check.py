"""independent checker: check.py circuit.json -- scalar evaluation on all 2^(n*w) inputs"""
import sys, json, itertools
c = json.load(open(sys.argv[1])); n, w, V = c['n'], c['w'], c['n'] * c['w']
bad = 0
for bits in itertools.product((0, 1), repeat=V):
    vals = list(bits)
    for tab, a, b in c['gates']: assert a < len(vals) and b < len(vals); vals.append(tab[2 * vals[a] + vals[b]])
    keys = sorted(int(''.join(map(str, bits[i * w:(i + 1) * w])), 2) for i in range(n))
    exp = [(keys[i] >> (w - 1 - j)) & 1 for i in range(n) for j in range(w)]
    if [vals[o] for o in c['outputs']] != exp: bad += 1
print('inputs', 2 ** V, 'bad', bad, 'gates', len(c['gates']), 'SORTS' if bad == 0 else 'FAIL')
