"""Split patterns for the layer menu.

For layer j and pattern p in {0,1}^n (not constant; constant p are the old Z items), fix bit j of key i to p_i.
Validity (brute force over all residual assignments, independent of any circuit):
  j = 0 (top layer): residual kept-bit outputs must equal [sort(keys with p_i=0) ++ sort(keys with p_i=1)] (two independent sorters).
  j > 0            : residual kept-bit outputs must equal sort of the kept-bit values of the residual keys (lm.valid_item).
Kill of an item for a family circuit c: kill = N(c) - N(residual); N(residual) = N(c) - kill.

usage: python3 split.py   (reads ../best_*, ../bestZ_*, ../ls_*_s*.json; prints the tables)
"""
import os, sys, json, glob, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
LM = os.path.dirname(HERE)
sys.path.insert(0, LM)
import lm, kf

CELLS = [(3, 2), (3, 3), (4, 2)]


def valid_split(n, wp, it):
    if it['j'] > 0:
        return lm.valid_item(n, wp, it)
    V = n * wp; idx, surv = lm.residual_idx(V, it['rho']); kept = it['kept']
    keys = np.stack([sum(((idx >> (V - 1 - (i * wp + j))) & 1) << (wp - 1 - j) for j in range(wp)) for i in range(n)])
    full_sorted = np.sort(keys, axis=0)
    def kv(x): return sum(((x >> (wp - 1 - j)) & 1) << (len(kept) - 1 - t) for t, j in enumerate(kept))
    g0 = [i for i in range(n) if it['p'][i] == 0]; g1 = [i for i in range(n) if it['p'][i] == 1]
    expect = np.concatenate([np.sort(kv(keys[g0]), axis=0), np.sort(kv(keys[g1]), axis=0)])
    return bool(np.array_equal(kv(full_sorted), expect))


def split_items(n, wp):
    valid, invalid, per = [], [], {}
    for j in range(wp):
        kept = [x for x in range(wp) if x != j]
        for p in itertools.product((0, 1), repeat=n):
            if len(set(p)) == 1: continue          # constant patterns = old Z items
            rho = {i * wp + j: ('c', p[i]) for i in range(n)}
            it = dict(name=f'S{j}={"".join(map(str, p))}', type='S0' if j == 0 else 'S', j=j, kept=kept, rho=rho, p=p)
            ok = valid_split(n, wp, it)
            per.setdefault(j, [0, 0]); per[j][0 if ok else 1] += 1
            (valid if ok else invalid).append(it)
    return valid, invalid, per


def families(n, wp):
    F = {}
    for f in [f'best_{n}_{wp}.json', f'bestZ_{n}_{wp}.json'] + sorted(os.path.basename(x) for x in glob.glob(os.path.join(LM, f'ls_{n}_{wp}_s*.json'))):
        F[f.replace('.json', '')] = json.load(open(os.path.join(LM, f)))
    F['nat-net-std-xor'] = lm.network_circuit(n, wp, kf.NETS[n], 'xor')
    F['nat-net-std-mux'] = lm.network_circuit(n, wp, kf.NETS[n], 'mux')
    F['nat-net-std-pxor'] = lm.network_circuit(n, wp, kf.NETS[n], 'pxor')
    F['nat-rank-ripple'] = lm.rank_circuit(n, wp, 'ripple')
    F['nat-rank-prefix'] = lm.rank_circuit(n, wp, 'prefix')
    return F


def main():
    for n, wp in CELLS:
        old = lm.make_items(n, wp)
        valid, invalid, per = split_items(n, wp)
        print(f'== cell ({n},{wp}) old items={len(old)}  split valid={len(valid)} invalid={len(invalid)}  per layer j [valid,invalid]={per}', flush=True)
        ctx = lm.Ctx(n, wp, items=old + valid)
        no = len(old)
        for fam, c in families(n, wp).items():
            N0, ks = ctx.N_and_kills(c, check=True)
            ko, ksp = ks[:no], ks[no:]
            oi = int(np.argmax(ko)); si = int(np.argmax(ksp)) if ksp else 0
            comb = max(ks)
            top = sorted(range(len(ksp)), key=lambda t: -ksp[t])[:3]
            print(f'({n},{wp}) {fam:24s} N={N0:4d} | old max={ko[oi]:3d} [{old[oi]["name"]}] | split max={ksp[si]:3d} '
                  f'[{valid[si]["name"]}, N(res)={N0 - ksp[si]}] | combined={comb:3d} | split>old-max: {sum(k > ko[oi] for k in ksp)}', flush=True)
            print('     top split:', ', '.join(f'{valid[t]["name"]}: N(res)={N0 - ksp[t]} kill={ksp[t]}' for t in top), flush=True)


if __name__ == '__main__':
    main()
