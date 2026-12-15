"""Per-key totals for NAND checkers: family NF drop (all members, as in Nand/PerBit) vs cone-restricted
semantic kill (nand_tools.Kill.sem: closure from the output) when key 0 := 0^w or key n-1 := 1^w."""
import sys, os, glob, json
sys.path.insert(0, '../machine')
from circ import Circ
from nand_tools import Kill
from perbit_checker import load, tables, NF
rows = []
for f in sorted(glob.glob('../machine/nand/checker_*.json') + glob.glob('../machine/nand/circ_check_*_annealed.json')):
    n, w, gates, o = load(f)
    if n < 3 or n * w > 16: continue
    N = n * w
    c = Circ(N, [[a, b, [1, 1, 1, 0]] for a, b in gates], [o])
    K = Kill(c, n, w)
    v, l, m = tables(n, w, gates, {}); nf0 = NF(v, l, m, N)
    r = dict(file=os.path.basename(f), n=n, w=w, size=len(gates))
    for name, key, b in (('key0', 0, 0), ('keylast', n - 1, 1)):
        fx = {key * w + j: b for j in range(w)}
        v, l, m = tables(n, w, gates, fx)
        r[name + '_NFdrop'] = nf0 - NF(v, l, m, N)
        r[name + '_semkill'] = K.sem(fx)
    rows.append(r); print(json.dumps(r), flush=True)
json.dump(rows, open('key_totals.json', 'w'), indent=0)
