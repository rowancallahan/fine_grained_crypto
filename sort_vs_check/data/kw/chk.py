import itertools
def ok(n,w):
    for ks in itertools.product(range(2**w),repeat=n):
        h=[k>>(w-1) for k in ks];L=[k&(2**(w-1)-1) for k in ks]
        seq=[]
        for i in range(n-1):
            T=int(L[i]>L[i+1]); seq+= [h[i],h[i]^T]
        seq.append(h[-1])
        if all(seq[j]<=seq[j+1] for j in range(len(seq)-1))!=all(ks[i]<=ks[i+1] for i in range(n-1)): return False
    return True
print([(n,w,ok(n,w)) for n in (2,3,4) for w in (2,3)])
