exec(open('rfam.py').read().split("for c in (0,1):")[0])
import sys
tv=int(sys.argv[1])
def rt2(t,c):
    free=[i for i in range(4) if i!=t]
    outs=[]
    for k in range(4):
        tb=0
        for m in range(8):
            z=[0]*4;z[t]=c
            for j,i in enumerate(free): z[i]=(m>>j)&1
            tb|=sort_out(*z)[k]<<m
        outs.append(tb)
    return outs
res=[]
for c in (0,1):
    o=rt2(tv,c); tg=[o[2],o[3]]
    F=fams(tg,4)
    U=set()
    for f in F: U|=set(f)
    print(tv,c,len(F),len(U),file=sys.stderr)
    res.append(sorted(U))
print(" ".join(map(str,res[0]))+" | "+" ".join(map(str,res[1])))
