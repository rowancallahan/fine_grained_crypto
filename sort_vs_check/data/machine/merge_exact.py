"""exact MERGE(a,b) of sorted thermometer-ordered inputs (descending), outputs T_1..T_{a+b}"""
import sys, json, time
from exact import synth
def merge_task(a,b):
    N=a+b; rows=[]; 
    for i in range(a+1):
        for j in range(b+1):
            x=0
            for p in range(i): x|=1<<p
            for p in range(j): x|=1<<(a+p)
            rows.append((x,i+j))
    T=[[int(w>=k) for _,w in rows] for k in range(1,N+1)]
    return N,[x for x,_ in rows],T
if __name__=='__main__':
    a,b,smax,to=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
    N,rows,T=merge_task(a,b)
    for s in range(1,smax+1):
        t=time.time(); r=synth(N,rows,T,s,timeout=to); print(a,b,s,r[0],round(time.time()-t,1),flush=True)
        if r[0]=='SAT': print(json.dumps({'a':a,'b':b,'s':s,'gates':r[1],'outs':r[2]}),flush=True); break
        if r[0]=='TIMEOUT': break
