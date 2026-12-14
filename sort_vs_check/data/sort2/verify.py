import json,sys
def run(c):
    n,w,N=c['n'],c['w'],c['n']*c['w']; ok=True
    for x in range(1<<N):
        v=[(x>>p)&1 for p in range(N)]
        for j,k,t in c['gates']: v.append(t[2*v[j]+v[k]])
        out=[v[o] for o in c['outputs']]
        ks=sorted(int(''.join(str((x>>(i*w+j))&1) for j in range(w)),2) for i in range(n))
        exp=[(ks[i]>>(w-1-j))&1 for i in range(n) for j in range(w)]
        assert out==exp,(x,out,exp)
    return len(c['gates'])
if __name__=='__main__':
    for l in open(sys.argv[1]):
        d=json.loads(l); c=d.get('circuit')
        if c and c['kind']=='sort': print(c['n'],c['w'],run(c))
