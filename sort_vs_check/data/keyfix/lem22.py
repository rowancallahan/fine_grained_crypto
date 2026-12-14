"""(2,2): with B=2w=4 every non-output class must survive all 4 fixings; a gate with a direct variable input never survives
(its restriction equals its other input's). So non-output gates take only output wires as inputs. Check if the 4 outputs
are derivable then, i.e. each of max0,min0 is ONE gate over vars+other outputs (and no free intermediates exist)."""
import itertools
exec(open('exact22.py').read().split("B = int")[0])
outs=OUT; print('outputs (normed):',[hex(o) for o in outs])
wires=[norm(v) for v in var]
def gates(a,b):
    for t in (a^b,a&b,a&(b^FULL),(a^FULL)&b,(a^FULL)&(b^FULL)): yield norm(t)
# available pool: vars + outputs reachable in some order; non-output gates over outputs only
pool=set(wires); have=set()
changed=True
while changed:
    changed=False
    for a,b in itertools.combinations(sorted(pool),2):
        for t in gates(a,b):
            if t in outs and t not in have: have.add(t); pool.add(t); changed=True
print('outputs derivable by single gates from vars+outputs:',len(have),'of',len(set(outs)))
# non-output gates over outputs only (no vars): survivors?
O=sorted(have); cand=set()
for a,b in itertools.combinations(O,2):
    for t in gates(a,b):
        if t not in TRIV and t not in outs: cand.add(t)
good=[]
for t in cand:
    ks=[rkey(t,idx) for idx in restr]
    if all(k not in RT[r] for r,k in enumerate(ks)): good.append(t)
print('non-output gates over outputs only that are nontrivial under all 4 fixings:',len(good))
