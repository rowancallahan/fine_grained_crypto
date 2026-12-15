"""Adversary for the key-kill lemma (NAND): anneal NAND sorters minimising
min_i max_{b in 0,1} semantic kill(key i := b^w)   (nand_tools.Kill.sem).
usage: python3 anneal_perkey.py n w minutes seed [cap_factor]"""
import json, glob, sys, time
from circ import Circ, verify
from nand_tools import Kill, anneal

def obj_parts(c, n, w):
    K = Kill(c, n, w)
    return min((max(K.sem({i*w+j: b for j in range(w)}) for b in (0, 1)), i) for i in range(n))

n, w, mins, seed = map(int, sys.argv[1:5]); cap = float(sys.argv[5]) if len(sys.argv) > 5 else 1.5
start = min((Circ.from_json(json.load(open(f))) for f in glob.glob(f'nand/circ_sort_{n}_{w}_*.json')),
            key=lambda c: obj_parts(c, n, w))
verify(start, 'sort', n, w)
f0 = obj_parts(start, n, w)
print('start', start.size, f0, flush=True)
best, fb, hist = anneal(start, 'sort', n, w, lambda c: obj_parts(c, n, w)[0], int(cap * start.size),
                        time.time() + 60 * mins, seed=seed, slack=1, worse_p=0.2,
                        log=lambda s: print(s, flush=True))
verify(best, 'sort', n, w)
res = dict(n=n, w=w, seed=seed, start_size=start.size, start_obj=f0, size=best.size, obj=obj_parts(best, n, w),
           target=5*w-2, accepted=len(hist))
print(json.dumps(res), flush=True)
json.dump(best.to_json('sort', n, w), open(f'nand/circ_sort_{n}_{w}_anneal_perkey_s{seed}.json', 'w'))
