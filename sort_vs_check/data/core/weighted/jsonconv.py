import json, itertools
def ev(d, x, opord):
    v=list(x)
    for a,b,tt in d['gates']: v.append(tt[opord(v[a],v[b])])
    return [v[o] for o in d['outputs']]
def check(fn):
    d=json.load(open(fn)); n,w=d['n'],d['w']
    for msb in (True,False):
        for opname,opord in (('2a+b',lambda a,b:2*a+b),('a+2b',lambda a,b:a+2*b)):
            ok=True
            for keys in itertools.product(range(1<<w),repeat=n):
                x=[(keys[k]>>(w-1-j if msb else j))&1 for k in range(n) for j in range(w)]
                s=sorted(keys); want=[(s[k]>>(w-1-j if msb else j))&1 for k in range(n) for j in range(w)]
                if ev(d,x,opord)!=want: ok=False;break
            if ok: return msb,opname
for f in ['sort_2_2','sort_2_3','sort_3_2','sort_3_3','sort_3_1']: print(f, check('../../machine/circuits/%s.json'%f))
