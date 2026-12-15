import sys, itertools
V=[43690,52428,61680,65280]
nrm=lambda t: t^65535 if t&1 else t
T=[]
for k in range(1,5):
    T.append(nrm(sum(1<<a for a in range(16) if bin(a).count('1')>=k)))
def ops(u,v):
    return [u&v,u&~v&65535,~u&65535&v,~u&~v&65535,u^v]
def buildable(S):
    have=set(V); rem=set(S); steps=[]
    while rem:
        prog=False
        for x in sorted(rem):
            el=list(have)
            for u in el:
                for v in el:
                    if u!=v and x in {nrm(o) for o in ops(u,v)}:
                        have.add(x); rem.discard(x); steps.append((x,u,v)); prog=True; break
                else: continue
                break
        if not prog: return None
    return steps
def restr(t,v,c):
    r=0
    for a in range(16):
        b=(a|(1<<v)) if c else (a&~(1<<v))
        if t>>b&1: r|=1<<a
    return r
def kills(S):
    out=[]
    for v in range(4):
        for c in (0,1):
            d={nrm(restr(t,v,c)) for t in S}-{0}-set(V)
            out.append(len(S)-len(d))
    return out
def useful(steps):
    # ancestors of thresholds under the found derivation
    par={x:(u,v) for x,u,v in steps}; anc=set(); st=[t for t in T]
    while st:
        x=st.pop()
        if x in anc or x not in par: continue
        anc.add(x); st+=list(par[x])
    return anc
for line in sys.stdin:
    S=[int(x) for x in line.split()]
    if not S: continue
    st=buildable(S)
    print("size",len(S),"nontrivial",all(x and x not in V and x==nrm(x) for x in S),
          "thr in S",all(t in S for t in T),"buildable",st is not None,
          "kills",kills(S),"max",max(kills(S)),
          "all-in-derivation-ancestors-of-thr", st is not None and set(S)<=useful(st))
    if st: print("  derivation:",st)
