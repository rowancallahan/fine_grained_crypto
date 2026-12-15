#!/usr/bin/env python3
"""Gate-elimination statistics on the optimal NAND circuits in results.jsonl.
For restriction rho (input bit fixed, or whole key fixed to all-0 / all-1):
  const  = gates whose function is constant on the subcube
  live   = non-constant gates reachable from non-constant output wires through non-constant gates
  kill   = size - live   (constant + dead gates)
  kill2  = kill + gates that duplicate (same function on the subcube) an earlier live wire  (merge)
  fanout = number of gates reading the fixed input(s) directly
prints per (kind,n,w): min over circuits of max over restrictions, and per-restriction detail."""
import json, sys, itertools
from nandsat import targets

def analyse(kind, n, w, c):
    N = n*w; R = 1<<N; full = (1<<R)-1
    tt = [sum(((x>>p)&1)<<x for x in range(R)) for p in range(N)]
    for j,k in c['gates']: tt.append(full & ~(tt[j] & tt[k]))
    gates = c['gates']; outs = c['outputs']; S = len(gates)
    def restrict(fixed):  # fixed: dict pos->val
        mask = sum(1<<x for x in range(R) if all(((x>>p)&1)==v for p,v in fixed.items()))
        isconst = lambda i: (tt[i] & mask) in (0, mask)
        live = set(); stack = [o for o in outs if o >= N and not isconst(o)]
        while stack:
            g = stack.pop()
            if g in live: continue
            live.add(g)
            for u in gates[g-N]:
                if u >= N and not isconst(u): stack.append(u)
        kill = S - len(live)
        seen = {}; dup = 0
        for i in range(N): seen[tt[i] & mask] = 1
        for g in sorted(live):
            f = tt[g] & mask
            if f in seen: dup += 1
            else: seen[f] = 1
        ncon = sum(1 for g in range(N, N+S) if isconst(g))
        fan = sum(1 for (j,k) in gates if any(p in fixed for p in (j,k)))
        return kill, kill+dup, ncon, fan
    bit = {}; key = {}
    for p in range(N):
        for v in (0,1): bit[p,v] = restrict({p:v})
    for i in range(n):
        for v in (0,1): key[i,v] = restrict({i*w+j: v for j in range(w)})
    # key fixed to extreme (0..0 or 1..1) only; also MSB-bit-of-key-i fixed handled in bit
    col = {}
    for j in range(w):
        for v in (0,1): col[j,v] = restrict({i*w+j: v for i in range(n)})
    return bit, key, col

if __name__ == '__main__':
    rows = [json.loads(l) for l in open('results.jsonl')]
    out = []
    for r in rows:
        if not r['circuits']: continue
        kind,n,w = r['kind'],r['n'],r['w']; S = r['upper']
        res = []
        for c in r['circuits']:
            bit, key, col = analyse(kind,n,w,c)
            res.append({'bit': {f'{p},{v}': list(x) for (p,v),x in bit.items()},
                        'key': {f'{i},{v}': list(x) for (i,v),x in key.items()},
                        'col': {f'{j},{v}': list(x) for (j,v),x in col.items()}})
        # min over circuits of max over choices
        mm_bit = min(max(x[0] for x in (map(tuple,d['bit'].values()))) for d in res)
        mm_key = min(max(x[0] for x in (map(tuple,d['key'].values()))) for d in res)
        mm_bit2 = min(max(x[1] for x in (map(tuple,d['bit'].values()))) for d in res)
        mm_key2 = min(max(x[1] for x in (map(tuple,d['key'].values()))) for d in res)
        # min over circuits of min over bits of max(kill at 0, kill at 1)  (worst bit)
        worst_bit = min(min(max(d['bit'][f'{p},0'][0], d['bit'][f'{p},1'][0]) for p in range(n*w)) for d in res)
        worst_bit_best = min(max(min(d['bit'][f'{p},0'][0], d['bit'][f'{p},1'][0]) for p in range(n*w)) for d in res)
        worst_bit_min = min(min(min(d['bit'][f'{p},0'][0], d['bit'][f'{p},1'][0]) for p in range(n*w)) for d in res)
        mm_col = min(max(x[0] for x in map(tuple,d['col'].values())) for d in res)
        mm_col2 = min(max(x[1] for x in map(tuple,d['col'].values())) for d in res)
        mm_lsb = min(max(d['col'][f'{w-1},{v}'][0] for v in (0,1)) for d in res)
        mm_lsb2 = min(max(d['col'][f'{w-1},{v}'][1] for v in (0,1)) for d in res)
        out.append({'minmax_col_kill':mm_col,'minmax_col_kill_merge':mm_col2,'minmax_lsbcol_kill':mm_lsb,'minmax_lsbcol_kill_merge':mm_lsb2,'kind':kind,'n':n,'w':w,'size':S,'ncircuits':len(res),
                    'minmax_bit_kill':mm_bit,'minmax_bit_kill_merge':mm_bit2,
                    'minmax_key_kill':mm_key,'minmax_key_kill_merge':mm_key2,
                    'min_over_circuits_of_min_over_bits_of_best_value_kill': worst_bit_best,
                    'min_over_circuits_over_bits_min_kill': worst_bit_min,
                    'detail_first_circuit': res[0]})
        print(kind,n,w,'size',S,'#circ',len(res),'minmax bit',mm_bit,'(+merge',mm_bit2,') minmax key',mm_key,'(+merge',mm_key2,')',
              'min-over-bits-of-best-value',worst_bit_best,'min-any-kill',worst_bit_min,'| column-fix minmax',mm_col,mm_col2,'LSB-column',mm_lsb,mm_lsb2)
    json.dump(out, open('kills.json','w'), indent=1)
