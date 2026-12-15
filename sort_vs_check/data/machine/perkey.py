"""Per-key alive gates: base assignment = n distinct evenly spaced key values (so a free key can land
anywhere). A_i = gates whose function of key i (others at base) is non-constant and not a literal
(±input bit of key i). Reports |A_i| / (w log2 n) min/avg over i, and joint fraction |A_i ∩ A_j| / |A_i|."""
import json, math, itertools
from circ import apply_tt
import programs as P, tricks as T
def base_vals(n, w):
    return [ (m * ((1 << w) - 1)) // (n - 1) for m in range(n) ]
def alive(c, n, w, i, base):
    R = 1 << w; mask = (1 << R) - 1
    words = []
    for k in range(n):
        for j in range(w):
            if k == i:
                b = w - 1 - j; wd = 0
                for x in range(R):
                    if (x >> b) & 1: wd |= 1 << x
                words.append(wd)
            else:
                words.append(mask if (base[k] >> (w - 1 - j)) & 1 else 0)
    lits = set()
    for j in range(w):
        f = words[i * w + j]; lits.add(f); lits.add(f ^ mask)
    v = list(words); A = set()
    for g, (a, b, tt) in enumerate(c.gates):
        f = apply_tt(tt, v[a], v[b], mask); v.append(f)
        if f != 0 and f != mask and f not in lits: A.add(g)
    return A
def fams(n, w):
    d = {'batcher': P.sorter_net(n, w, P.net_batcher(n)), 'insertion': P.sorter_net(n, w, P.NETWORKS['insertion'](n)),
         'rank_route': T.build_rank(n, w)[0]}
    if (1 << w) * n <= 20000: d['bucket'] = T.build_bucket(n, w)[0]
    return d
def main():
    rows = []
    for n in (4, 8, 16, 32):
      L = int(math.log2(n))
      for w in sorted({L, 2 * L}):
          if n * w > 256: continue
          base = base_vals(n, w)
          for name, c in fams(n, w).items():
              As = [alive(c, n, w, i, base) for i in range(n)]
              sz = [len(a) for a in As]
              joint = [len(As[i] & As[j]) / max(1, len(As[i])) for i in range(n) for j in range(n) if i != j]
              adj = [len(As[i] & As[i + 1]) / max(1, len(As[i])) for i in range(n - 1)]
              r = dict(n=n, w=w, family=name, size=c.size, alive_min=min(sz), alive_avg=round(sum(sz) / n, 1),
                       min_per_wlogn=round(min(sz) / (w * L), 2), avg_per_wlogn=round(sum(sz) / n / (w * L), 2),
                       joint_avg=round(sum(joint) / len(joint), 3), joint_adjacent=round(sum(adj) / len(adj), 3),
                       sum_alive_over_size=round(sum(sz) / c.size, 2))
              rows.append(r); print(json.dumps(r), flush=True)
    json.dump(rows, open('perkey.json', 'w'), indent=0)

if __name__ == '__main__':
    main()
