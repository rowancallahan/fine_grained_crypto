"""Per (key,side) death categories for NAND sorter circuits. usage: analyze_kk.py [--detail]"""
import sys, glob, json
from kklib import *
MM='/tmp/claude-0/s/778134310358/scratchpad/mm/sort_vs_check/data/machine/nand/'
def circuits():
    out=[]
    for f in sorted(glob.glob(MM+'circ_sort_[34]_[23]_*.json')):
        c=from_machine_file(f); out.append((f.split('circ_sort_')[1][:-5],c))
    for f in sorted(glob.glob('out/*.json')):
        d=json.load(open(f)); out.append(('kk_'+f.split('/')[-1][:-5],C(d['n'],d['w'],d['gates'],d['outputs'])))
    return out
def support(c,f):
    s=0
    for p in range(c.N):
        # depends on p?
        g0=f&~c.V[p]; g1=f&c.V[p]
        if (g0<<(1<<p))&c.M!=g1: s|=1<<p
    return s
def analyze(c,key,side):
    n,w,N=c.n,c.w,c.N
    cl=c.classes(); A=c.atoms(); fixed=set(range(key*w,key*w+w)); fm=sum(1<<p for p in fixed)
    outcls=set(c.tt[o] for o in c.outputs)
    res={f:c.restrict(f,key,side) for f in cl}
    dead={}; groups={}
    for f,g in res.items():
        if g==0 or g==c.M: dead[f]='const'
        elif g in A: dead[f]='atom'
        else: groups.setdefault(g,[]).append(f)
    # fixed-literal readers
    def reads_fixed(f):
        return any(any(x in fixed for x in c.gates[x_-N]) and c.gates[x_-N][0]!=c.gates[x_-N][1] for x_ in cl[f])
    cat={'a_out_const':0,'b_fanin_of_outconst':0,'d_keyonly':0,'g_ctrl_reader':0,'e_other_const':0,'f_atom':0,'c_merge':0}
    seen=set()
    # outputs that become constant
    aset=[f for f in cl if f in outcls and dead.get(f)=='const']
    # also output wires that are atoms/consts originally ignored
    bset=set()
    for f in aset:
        for x in cl[f]:
            if x in c.outputs:
                for u in c.gates[x-N]:
                    if u>=N:
                        fu=c.tt[u]
                        if fu in cl and dead.get(fu)=='const' and fu not in aset: bset.add(fu)
    for f,t in dead.items():
        if f in aset: cat['a_out_const']+=1
        elif f in bset: cat['b_fanin_of_outconst']+=1
        elif support(c,f)&~fm==0: cat['d_keyonly']+=1
        elif t=='const' and reads_fixed(f): cat['g_ctrl_reader']+=1
        elif t=='const': cat['e_other_const']+=1
        else: cat['f_atom']+=1
    for g,fs in groups.items(): cat['c_merge']+=len(fs)-1
    cat['kill']=sum(cat.values()); cat['M']=len(cl)
    return cat
if __name__=='__main__':
    TERMS=['a_out_const','b_fanin_of_outconst','d_keyonly','g_ctrl_reader','e_other_const','f_atom','c_merge','kill']
    summ={}
    for name,c in circuits():
        if not c.sorts(): print('NOSORT',name); continue
        key=(c.n,c.w)
        tab={(k,s):analyze(c,k,s) for k in range(c.n) for s in (0,1)}
        am=max(tab,key=lambda x:tab[x]['kill']); mn=min(tab,key=lambda x:tab[x]['kill'])
        # adversarial point: the choice (key,side) maximising kill (the prover's choice)
        r=summ.setdefault(key,{'maxkill_min':(10**9,None),'terms_at_argmax':{},'terms_min_over_all':{},'pm':{}})
        mk=tab[am]['kill']
        if mk<r['maxkill_min'][0]: r['maxkill_min']=(mk,name)
        for t in TERMS:
            r['terms_at_argmax'][t]=min(r['terms_at_argmax'].get(t,10**9),tab[am][t])
            r['terms_min_over_all'][t]=min(r['terms_min_over_all'].get(t,10**9),min(v[t] for v in tab.values()))
        # min over circuits of max over (key,side) of terms by side
        for s in (0,1):
            for t in TERMS:
                v=max(tab[(k,s)][t] for k in range(c.n))
                r['pm'].setdefault((s,t),10**9); r['pm'][(s,t)]=min(r['pm'][(s,t)],v)
        if '--detail' in sys.argv and name.startswith('kk_'):
            print(name,len(c.gates),{k:tab[k] for k in tab})
    for key,r in sorted(summ.items()):
        n,w=key
        print(f'== (n={n},w={w}) 5w={5*w} 5w-1={5*w-1}: min over circuits of max-kill = {r["maxkill_min"]}')
        print('  terms at the argmax-kill (key,side), min over circuits:',r['terms_at_argmax'])
        print('  terms min over ALL (key,side) and circuits:',r['terms_min_over_all'])
        print('  per side, min over circuits of (max over keys) of term:',{f'{s}:{t}':r['pm'][(s,t)] for s in (0,1) for t in TERMS})
