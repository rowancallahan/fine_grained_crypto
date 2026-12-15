"""amort_run.py <n> <w> [families,...]: table over builders.  python3 amort_run.py 3 3"""
import sys, glob
from amort_lib import *
def families(n, w):
    out = []
    for var in ('xor', 'mux', 'prefix'):
        out.append((f'net_{var}', build(n, w, var)))
    for var in ('xor', 'mux'):
        for s in range(2): out.append((f'mask_layer_{var}_s{s}', build(n, w, var, 'layer', random.Random(s))))
        out.append((f'mask_chain_{var}', build(n, w, var, 'chain')))
        out.append((f'mask_gray_{var}', build(n, w, var, 'gray')))
    if n == 2: out.append(('gadget_xor', build(n, w, 'xor', gadget=True)))
    for nm, p in (('bz', f'blockzero/sorter_{n}_{w}_1.json'), ('bz', f'layermenu/bzfam/sorter_{n}_{w}_1.json'), ('bz2', f'layermenu/bzfam/sorter_{n}_{w}_2.json')):
        p = os.path.join(BASE, p)
        if os.path.exists(p): out.append((nm, load_bz(p)))
    for p in glob.glob(os.path.join(BASE, f'cell33/machine_sort_{n}_{w}.json')):
        out.append(('machine', load(p)))
    return out
if __name__ == '__main__':
    n, w = int(sys.argv[1]), int(sys.argv[2]); only = sys.argv[3].split(',') if len(sys.argv) > 3 else None
    fam = families(n, w); Ns = []
    res = []
    for nm, c in fam:
        if only and nm not in only: continue
        t = time.time()
        F, rows = layer_table(c, 2 if F_ok(c) else 1) if False else layer_table(c, 2)
        s = summarize(F, rows); res.append((nm, F, rows, s))
        print(f"{nm}: n={n} w={w} N={s['N']} tightbest={s['tight_best']} tightany={s['tight_any']} weak={s['weak']} bestkp={s['bestkp']} S={s['S']} a={s['a']:.2f} kill={[r['kill'] for r in rows]} RC={[r['RC'] for r in rows]} ({time.time()-t:.0f}s)", flush=True)
    bk = best_known(n, w, min(r[3]['N'] for r in res))
    print('best known sorter', bk)
