import json,sys,itertools
def check(c):
    n=c['n']; g=c['gates']; outs=c['outputs']
    for x in range(1<<n):
        v=[(x>>i)&1 for i in range(n)]
        for a,b,t in g: v.append(t[2*v[a]+v[b]])
        w=sum(v[:n]); ks=sorted(v[:n])
        assert [v[o] for o in outs]==ks,(x,)
    return True
if __name__=='__main__':
    for l in sys.stdin:
        l=l.strip()
        if not l.startswith('{'): continue
        d=json.loads(l); c=d.get('circuit',d)
        if c is None: continue
        print(c['n'],c['size'],len(c['gates']),check(c))
