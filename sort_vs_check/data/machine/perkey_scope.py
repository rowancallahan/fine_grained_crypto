"""Key-kill adversary in the scope 2^w >= n, n >= 4.  For each design (Batcher, insertion,
odd-even transposition, rank-and-route, bucket, best stored) report per basis
  min over keys i of max over b in {0,1} of semantic kill(key i := b^w).
B2: killprime.kill_table (complement merging).  NAND: to_nand + nand_cleanup, nand_tools.Kill.sem
(no complement merging); saved NAND circuits nand/circ_sort_n_w_*.json included.
Exact truth tables when n*w <= 16, else signatures on 2048 random inputs (approximation)."""
import json, glob, os, sys
from circ import Circ, simplify, verify
from killprime import kill_table, designs
import tricks as T
from sidebases import to_nand
from nand_tools import Kill, nand_cleanup

CELLS = [(4, 2), (4, 3), (5, 3), (8, 3), (8, 4)]

def nand_pk(c, n, w):
    K = Kill(c, n, w)
    return min((max(K.sem({i*w+j: b for j in range(w)}) for b in (0, 1)), i) for i in range(n))

out = []
for n, w in CELLS:
    ds = designs(n, w)
    if 'bucket' not in ds: ds['bucket'] = T.build_bucket(n, w)[0]
    f = f'circuits/sort_{n}_{w}.json'
    if os.path.exists(f): ds['best_stored'] = Circ.from_json(json.load(open(f)))
    for name, c in ds.items():
        if n * w <= 16: c = simplify(c)
        verify(c, 'sort', n, w)
        _, res = kill_table(c, n, w)
        pk = min((max(r[2] for r in res if r[0] == i), i) for i in range(n))
        rec = dict(n=n, w=w, basis='B2', design=name, size=c.size, perkey_kill=pk[0], key=pk[1], threshold=4*w-1)
        out.append(rec); print(json.dumps(rec), flush=True)
        d = nand_cleanup(to_nand(c)); verify(d, 'sort', n, w)
        pk = nand_pk(d, n, w)
        rec = dict(n=n, w=w, basis='NAND', design=name, size=d.size, perkey_kill=pk[0], key=pk[1], threshold=5*w-1)
        out.append(rec); print(json.dumps(rec), flush=True)
    for f in sorted(glob.glob(f'nand/circ_sort_{n}_{w}_*.json')):
        d = Circ.from_json(json.load(open(f))); pk = nand_pk(d, n, w)
        rec = dict(n=n, w=w, basis='NAND', design=os.path.basename(f), size=d.size, perkey_kill=pk[0], key=pk[1], threshold=5*w-1)
        out.append(rec); print(json.dumps(rec), flush=True)
json.dump(out, open('perkey_scope.json', 'w'), indent=0)
