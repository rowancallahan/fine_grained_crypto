import itertools
V=[43690,52428,61680,65280]; M=65535
nrm=lambda t: t^M if t&1 else t
def restr(t,v,c): return nrm(sum(1<<a for a in range(16) if t>>((a|1<<v) if c else (a&~(1<<v)))&1))
def cls(fs,vars_): return {nrm(f) for f in fs}-{0}-{V[i] for i in vars_}
T=[nrm(sum(1<<a for a in range(16) if bin(a).count('1')>=k)) for k in range(1,5)]
fams={'A':[4080,5736,13260,16380,27030,32768,49428,49980,59520,65256,65534],
      'B':[4080,5736,13260,16380,27030,32768,49980,59520,64704,65256,65534]}
for nm,F in fams.items():
    assert all(t in F for t in T) and len(cls(F,range(4)))==11
    one=[len(F)-len(cls([restr(f,v,c) for f in F],range(4))) for v in range(4) for c in (0,1)]
    best2=0
    for v,c in itertools.product(range(4),(0,1)):
        F1=list(cls([restr(f,v,c) for f in F],range(4)))
        for u,d in itertools.product([x for x in range(4) if x!=v],(0,1)):
            F2=cls([restr(f,u,d) for f in F1],range(4))
            best2=max(best2,len(F)-len(F2))
    print(nm,'single kills',one,'best two-step kill',best2)
