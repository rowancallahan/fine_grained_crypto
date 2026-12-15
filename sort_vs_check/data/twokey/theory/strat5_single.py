"""Single-top fixings and chain: for each family, top i, c: kill(t_i:=c), static_i,c = |R_i u {extreme output T_c}| (R_i = reps whose first gate reads t_i),
ex = kill - static.  Report sum over c, and the nested chain (t_1,...,t_{n-2} then pair) excess per step for uniform c."""
import sys, itertools
from strat5_lib import *
def run(name, c):
    F = Fam(c); n = F.n
    if not kf.sort_ok(c, F.cols): return
    # extreme outputs: rank 0 top output = AND-type (min of tops) -> dies for t:=0 ; rank n-1 top output = OR -> dies for t:=1
    out_top = [F.c['outputs'][i * F.w] for i in range(n)]
    ext = {0: kf.norm(F.cols[out_top[0]]), 1: kf.norm(F.cols[out_top[n - 1]])}
    rep_of = {kf.norm(F.cols[r]): r for r in F.reps}
    rows = []
    for i in range(n):
        Ri = {r for r in F.R if F.tops[i] in F.gate[r][1:]}
        for cc in (0, 1):
            k = len(F.D({F.tops[i]: cc})); st = len(Ri | {rep_of[ext[cc]]})
            rows.append((i, cc, k, st, k - st))
    s = [min(rows[2 * i + 1][4] + rows[2 * i][4] for i in range(n))]
    ex0 = min(r[4] for r in rows if r[1] == 0); ex1 = min(r[4] for r in rows if r[1] == 1)
    # chain excess per step, uniform c
    chains = {}
    for cc in (0, 1):
        fixed = {}; prev = set(); steps = []
        for i in range(n - 2):
            fixed[F.tops[i]] = cc; D = F.D(dict(fixed)); steps.append(len(D - prev)); prev = D
        D = F.D(F.Z(cc)); steps.append(len(D - prev)); chains[cc] = steps
    print(f'{name} n={n} w={F.w}: min_i(ex0+ex1)={s[0]} min ex0={ex0} min ex1={ex1} | chain steps c=0 {chains[0]} c=1 {chains[1]}', flush=True)
if __name__ == '__main__':
    for name, c in families(): run(name, c)
    for p in sorted(glob.glob(os.path.join(HERE, '..', '..', 'layermenu', 'bzfam', '*.json')) + [os.path.join(HERE, '..', '..', 'blockzero', 'sorter_4_3_1.json')]):
        run('bz:' + os.path.basename(p), load_bz(p))
