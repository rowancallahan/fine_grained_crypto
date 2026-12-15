"""Per-bit key removal deaths in 3-key NAND sorters (pool from data/nand3).
Fix key k bit j to its 'min' value (v=0) or 'max' value (v=1) in the circuit's twisted order, prefix already fixed.
c(j) = NF drop at step j. Categories of atom-deaths: D1 out, D23 input of a dying output, D4 direct reader of x, other."""
import sys, json, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
def run(c):
    c=c.clean(); w=c.w; N=c.N; assert c.verify()
    F=c.tts(); full=ntt(N); G=list(range(N,len(F)))
    outs=set(c.outs); res=[]
    for k in range(NK):
        for v in (0,1):
            fix={}; cur=F[:]; row=[]
            for j in range(w):
                i=k*w+j; mb=(c.mask>>(w-1-j))&1
                atoms0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}
                fix2=dict(fix); fix2[i]=v^mb
                atoms1={0,full}|{var_tt(N,t) for t in range(N) if t not in fix2}
                nxt=[cof(f,i,v^mb,N) for f in cur]
                nf0=len({cur[g] for g in G if cur[g] not in atoms0}); nf1=len({nxt[g] for g in G if nxt[g] not in atoms1})
                dead=[g for g in G if cur[g] not in atoms0 and nxt[g] in atoms1]
                deadf={cur[g] for g in dead}
                cat=collections.Counter()
                dout=[g for g in dead if g in outs]
                din=set()
                for g in dout:
                    a,b=c.gates[g-N]
                    for p in (a,b):
                        if p in dead and p not in dout: din.add(p)
                for g in dead:
                    a,b=c.gates[g-N]
                    if g in dout: cat['D1']+=1
                    elif g in din: cat['D23'+('r' if i in (a,b) else '')]+=1
                    elif i in (a,b): cat['D4']+=1
                    else: cat['oth']+=1
                row.append((nf0-nf1,len(deadf),dict(cat),[c.gates[g-N] for g in dout]))
                fix=fix2; cur=nxt
            res.append((k,v,row))
    return res
if __name__=='__main__':
    W=int(sys.argv[1]); lim=int(sys.argv[2]) if len(sys.argv)>2 else 10**9
    recs=[json.loads(l) for l in open(D+'pool.jsonl')]
    recs=[d for d in recs if d['w']==W][:lim]
    mn=collections.defaultdict(lambda:10**9); mnsum=10**9; hist=collections.Counter(); ex={}
    for d in recs:
        c=Circ(d['w'],d['gates'],d['outs'],d['mask'])
        for k,v,row in run(c):
            s=sum(r[0] for r in row); mnsum=min(mnsum,s)
            for j,r in enumerate(row):
                key=(v,j); hist[(v,j,r[0])]+=1
                if r[0]<mn[key]: mn[key]=r[0]; ex[key]=(d['src'],d['size'],k,r)
    print('w',W,'circuits',len(recs),'min total over key',mnsum,'target 5w-1 =',5*W-1)
    for key in sorted(mn): print(' v=%d j=%d min c(j)=%d'%(key[0],key[1],mn[key]),'ex',ex[key])
    print(' hist (v,j,c):count', sorted(hist.items()))
