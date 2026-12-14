import itertools,sys
# inputs h,A,B ; truth table index = h*4+A*2+B
def tt(f): return sum(f(i>>2&1,i>>1&1,i&1)<<i for i in range(8))
def feas(h,A,B): return not((not h and A) or (h and B))
P=tt(lambda h,A,B:(h&(1-A)) if feas(h,A,B) else 1)
Q=tt(lambda h,A,B:(h|B) if feas(h,A,B) else 0)
ins=[tt(lambda h,A,B:h),tt(lambda h,A,B:A),tt(lambda h,A,B:B)]
M=255
ops=[lambda a,b:a&b,lambda a,b:a&~b&M,lambda a,b:~a&b&M,lambda a,b:a|b,lambda a,b:a^b,lambda a,b:~(a&b)&M,lambda a,b:~(a|b)&M,lambda a,b:~(a^b)&M,lambda a,b:(~a|b)&M,lambda a,b:(a|~b)&M]
def search(sig,k,targets):
    if all(t in sig for t in targets): return True
    if k==0: return False
    for i in range(len(sig)):
        for j in range(i+1,len(sig)):
            for o in ops:
                v=o(sig[i],sig[j])
                if v in sig: continue
                if search(sig+[v],k-1,targets): return True
    return False
for k in range(2,8):
    # complement outputs allowed free? B2 gates absorb negation; allow either polarity of each target
    ok=any(search(ins,k,[p,q]) for p in (P,~P&M) for q in (Q,~Q&M))
    print(k,ok); sys.stdout.flush()
    if ok:break
