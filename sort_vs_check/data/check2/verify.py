import json,sys
c=json.load(open(sys.argv[1]))['circuit']; n=c['n']; N=2*n
for x in range(1<<N):
    w=[(x>>p)&1 for p in range(N)]
    for j,k,tt in c['gates']: w.append(tt[2*w[j]+w[k]])
    ks=[2*w[2*i]+w[2*i+1] for i in range(n)]
    assert w[c['outputs'][0]]==int(ks==sorted(ks)),x
print('verified',sys.argv[1],len(c['gates']),'gates')
