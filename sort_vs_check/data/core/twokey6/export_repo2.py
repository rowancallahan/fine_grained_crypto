"""export the repo's two-key sorter circuits (key-major layouts) to the CircTest JSON format (var 2l+k)."""
import json,glob,os
def conv(w,gates):
    m=lambda i: (2*(i%w)+i//w) if i<2*w else i
    out=[]
    for g in gates:
        if isinstance(g[0],list): tt,a,b=g          # newupper: [tt,a,b]
        else: a,b,tt=g
        out.append([m(a),m(b),sum(int(t)<<i for i,t in enumerate(tt))])
    return out
os.makedirs('circuits/repo2',exist_ok=True)
for src in ('msb','lsb'):
    d=json.load(open('../../experiments/sort2_%s.json'%src))
    for w,c in d.items():
        if int(w)<=8: json.dump({'n':2*int(w),'w':int(w),'circuits':[conv(int(w),c['gates'])]},open('circuits/repo2/%s_%s.json'%(src,w),'w'))
for fn in glob.glob('../../twokey/newupper/circ_2_*.json'):
    e=json.load(open(fn)); w=e['w']
    json.dump({'n':2*w,'w':w,'circuits':[conv(w,e['gates'])]},open('circuits/repo2/newupper_%d.json'%w,'w'))
for w in (2,3,4,8):
    d=json.load(open('../../machine/circuits/sort_2_%d.json'%w))
    json.dump({'n':2*w,'w':w,'circuits':[conv(w,d['gates'])]},open('circuits/repo2/machine_%d.json'%w,'w'))
print(sorted(os.listdir('circuits/repo2')))
