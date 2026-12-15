"""Exhaustive check of the rank-bit identity for n+1<=4 keys, w<=3 (ascending sort, rank 0 = min, bit 0 = MSB).
n+1 keys, last key's top j bits = 0, x = its bit j, z0 = z with x:=0, m(z)=#{other keys with top j+1 bits all 0}:
out_r[j](z) == out_r[j](z0) OR (x AND [m(z)=r]) for every r in 0..n."""
import itertools
def out(keys,r,j,w): return (sorted(keys)[r]>>(w-1-j))&1
tot=0;bad=0;bad_alt=0
for nk in (2,3,4):
  for w in (1,2,3):
    for keys in itertools.product(range(1<<w),repeat=nk):
        last=keys[-1]
        for j in range(w):
            if last>>(w-j)&(1<<j)-1 if False else (last>>(w-j))!=0: continue   # top j bits zero
            x=(last>>(w-1-j))&1; z0=keys[:-1]+(last&~(1<<(w-1-j)),)
            m=sum(1 for k in keys[:-1] if (k>>(w-1-j))==0)
            for r in range(nk):
                tot+=1
                if out(keys,r,j,w)!=(out(z0,r,j,w)|(x&(m==r))): bad+=1
print('cases',tot,'violations',bad)
