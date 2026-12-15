import json, math
from circ import simplify, verify
import programs as P, tricks as T
BEST = {2:1,3:3,4:5,5:9,6:12,7:16,8:19,9:25,10:29,11:35,12:39,13:45,14:51,15:56,16:60}
chk = lambda n,w: (n-1)*(4*w-3)+(n-2)
def lb(n,w):
    if n == 2: return 4*w - 1
    v = 2*n*w + n - 3
    return max(v, 7*w - 1) if n == 3 else v
def best(n,w):
    cands = {'batcher': P.sorter_net(n,w,P.net_batcher(n))}
    if (1<<w)*n <= 20000 and w >= 2: cands['bucket'] = T.build_bucket(n,w)[0]
    if w == 1: cands['count'] = P.sorter_1bit_best(n)
    b = None
    for k,c in cands.items():
        s = simplify(c) if n*w <= 16 else c
        if b is None or s.size < b[1]: b = (k, s.size, s)
    how = verify(b[2],'sort',n,w)
    return b[0], b[1], how
cells = [(2,3),(2,8),(3,8),(4,8),(8,8),(16,8),(64,3),(64,8)] + [(n,8) for n in range(2,17)]
seen=set(); rows=[]
for n,w in cells:
    if (n,w) in seen: continue
    seen.add((n,w))
    k,s,how = best(n,w)
    cf = BEST.get(n)
    r = dict(n=n,w=w,best=k,size=s,verified=how,checker=chk(n,w),lb=lb(n,w),ratio=round(s/chk(n,w),2),
             margin=lb(n,w)-chk(n,w), bestknown_formula=(cf*(7*w-4) if cf else None))
    rows.append(r); print(json.dumps(r), flush=True)
# stress test LongKeySortBound 2 1 4: size >= 2 n w floor(log2 n), n >= 4, w >= floor(log2 n)
st=[]
for n in (4,5,6,8,12,16,32,64):
    L = int(math.log2(n))
    for w in sorted({L, L+1, 2*L}):
        if n*w > 1024: continue
        k,s,how = best(n,w)
        cf = BEST.get(n)
        r = dict(n=n,w=w,best=k,size=s,verified=how,bound=2*n*w*L,coef=round(s/(n*w*L),3),
                 per_nw=round(s/(n*w),2), formula_coef=(round(cf*(7*w-4)/(n*w*L),3) if cf else None))
        st.append(r); print('STRESS',json.dumps(r), flush=True)
json.dump({'cells':rows,'stress':st},open('longkey.json','w'),indent=0)
