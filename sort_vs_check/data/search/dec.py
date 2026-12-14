import sys
def dec(n,S):
    NB=1<<n; FULL=(1<<NB)-1
    var=[sum(1<<x for x in range(NB) if (x>>i)&1) for i in range(n)]
    names={var[i]:'x%d'%i for i in range(n)}
    wires=list(var)
    norm=lambda f: (~f)&FULL if f&1 else f
    rem=list(S)
    while rem:
        prog=False
        for f in rem:
            found=None
            for i in range(len(wires)):
                for j in range(i+1,len(wires)):
                    u,v=wires[i],wires[j]
                    for nm,c in (('%s & %s',u&v),('%s & ~%s',u&~v&FULL),('~%s & %s',~u&v&FULL),('~%s & ~%s',~u&~v&FULL),('%s ^ %s',u^v)):
                        if norm(c)==f:
                            found=(nm%(names[u],names[v]))+('  (neg)' if c!=f else ''); break
                    if found: break
                if found: break
            if found:
                names[f]='g%d'%(len(wires)-n); print(names[f],'=',found,' [%x]'%f); wires.append(f); rem.remove(f); prog=True; break
        if not prog: print('stuck',rem); break
n=int(sys.argv[1]); dec(n,[int(a,16) for a in sys.argv[2:]])
