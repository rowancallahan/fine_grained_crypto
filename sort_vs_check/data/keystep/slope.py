"""Best-of-2n extreme key-fixing kill on network families. usage: slope.py n w [skipsort]"""
import sys; sys.path.insert(0,'../keyfix')
import kf, plainvar as pv
n=int(sys.argv[1]); w=int(sys.argv[2])
nets={3:[(0,1),(1,2),(0,1)],4:kf.NETS[4],2:[(0,1)]}
for cn,comp in ((('a',pv.comp_a),('sel',pv.comp_sel)) if n*w<=20 else (('sel',pv.comp_sel),)):
    c=pv.sorter(n,w,comp,nets[n]); cols=kf.evaluate(c)
    ls=[]
    for k in range(n):
        for val in (0,(1<<w)-1):
            a,b=kf.loss(c,cols,kf.keyfix(c,cols,k,val)); ls.append(a-b)
    N=kf.loss(c,cols,{})[0]
    print(n,w,cn,'N',N,'losses',ls,'max',max(ls),'min',min(ls),'4w-2',4*w-2,'max/w %.2f'%(max(ls)/w),flush=True)
