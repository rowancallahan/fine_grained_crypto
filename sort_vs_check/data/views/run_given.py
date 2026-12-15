import json,sys
from run import *
rows=[]
for n in (6,7,8):
    for name,c in load_given(n):
        assert circ_ok(c)
        a=analyze(c); s=summarize(a); s.update(n=n,name=name,size=len(c['gates'])); rows.append(s)
json.dump(rows,open('results_given_678.json','w'))
