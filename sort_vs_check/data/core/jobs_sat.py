"""Exact minimum class count N (= B2 gates; outputs up to complement; constant/literal outputs free)
for 'jobs' on n keys of w bits (key i bit j at input i*w+j, MSB first).
usage: jobs_sat.py n w JOBS [maxG] [T]    JOBS = '+'-joined list of:
  cmpIJ  [key_I <= key_J]        ord   all pairwise cmp bits (I<J)
  minw / medw / maxw / wordK     the w bits of sorted key K (min=0, max=n-1)
  sort   all sorted bits
  chk    [keys sorted] (AND of adjacent cmps)   amin/amax/amed  [key 0 is min/max/median]
  move   oracle inputs (the pairwise cmp bits) appended to the inputs, promise = oracle correct,
         outputs = sorted bits (only alone, not joined)
Ascending G from 0; per-G timeout T s; prints first SAT and every UNSAT/TIMEOUT.
Symmetry breaking (WLOG): normal gates, nondegenerate, every gate read or an output, canonical order."""
import sys, time, itertools, multiprocessing as mp
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
n,w=int(sys.argv[1]),int(sys.argv[2]); JOBS=sys.argv[3].split('+')
maxG=int(sys.argv[4]) if len(sys.argv)>4 else 30; T=float(sys.argv[5]) if len(sys.argv)>5 else 600
pairs_ij=[(i,j) for i in range(n) for j in range(i+1,n)]
move='move' in JOBS; assert not move or JOBS==['move']
NI=n*w+(len(pairs_ij) if move else 0)
rows=[]; outs=[]
for r in range(1<<(n*w)):
    bits=[(r>>(n*w-1-p))&1 for p in range(n*w)]
    keys=[int(''.join(map(str,bits[i*w:(i+1)*w])),2) for i in range(n)]
    srt=sorted(keys); sb=[(k>>(w-1-j))&1 for k in srt for j in range(w)]
    cmp={(i,j):int(keys[i]<=keys[j]) for i in range(n) for j in range(n)}
    o=[]
    for J in JOBS:
        if J.startswith('cmp'): o.append(cmp[(int(J[3]),int(J[4]))])
        elif J=='ord': o+=[cmp[p] for p in pairs_ij]
        elif J in ('minw','medw','maxw') or J.startswith('word'):
            K={'minw':0,'medw':1,'maxw':n-1}.get(J) if not J.startswith('word') else int(J[4:])
            o+=sb[K*w:(K+1)*w]
        elif J in ('sort','move'): o+=sb
        elif J=='chk': o.append(int(all(keys[i]<=keys[i+1] for i in range(n-1))))
        elif J=='amin': o.append(int(all(keys[0]<=keys[j] for j in range(1,n))))
        elif J=='amax': o.append(int(all(keys[0]>=keys[j] for j in range(1,n))))
        elif J=='amed': o.append(int(any(keys[p]<=keys[0]<=keys[q] for p in range(1,n) for q in range(1,n) if p!=q)))
        else: raise SystemExit('bad job '+J)
    if move: bits=bits+[cmp[p] for p in pairs_ij]
    rows.append(bits); outs.append(o)
R=len(rows)
def nz(c): return tuple(c) if c[0]==0 else tuple(1-x for x in c)
lits={nz([rows[r][i] for r in range(R)]) for i in range(NI)}
T_=[]
for k in range(len(outs[0])):
    c=nz([outs[r][k] for r in range(R)])
    if len(set(c))>1 and c not in lits and c not in T_: T_.append(c)
def solve(G):
    pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
    val=lambda r,x: V('v',r,x)
    for r in range(R):
        for i in range(NI): cl.append([val(r,i)] if rows[r][i] else [-val(r,i)])
    pairs={}
    for g in range(G):
        x=NI+g; P=[(a,c) for a in range(x) for c in range(a+1,x)]; pairs[x]=P
        sel=[V('s',x,a,c) for a,c in P]; cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        f=lambda p,q,x=x: V('f',x,p,q); cl.append([-f(0,0)])
        e=[V('e1',x,q) for q in (0,1)]; cl.append(e)
        for q in (0,1): cl.extend([[-e[q],f(0,q),f(1,q)],[-e[q],-f(0,q),-f(1,q)]])
        e2=[V('e2',x,p) for p in (0,1)]; cl.append(e2)
        for p in (0,1): cl.extend([[-e2[p],f(p,0),f(p,1)],[-e2[p],-f(p,0),-f(p,1)]])
        for (a,c),s in zip(P,sel):
            for r in range(R):
                for p in (0,1):
                    for q in (0,1):
                        A=val(r,a) if p else -val(r,a); B=val(r,c) if q else -val(r,c)
                        cl.append([-s,-A,-B,-f(p,q),val(r,x)]); cl.append([-s,-A,-B,f(p,q),-val(r,x)])
    nodes=NI+G
    for o,col in enumerate(T_):
        sel=[V('o',o,x) for x in range(NI,nodes)]
        if not sel: return False
        cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        for x in range(NI,nodes):
            for r in range(R): cl.append([-V('o',o,x), val(r,x) if col[r] else -val(r,x)])
    for g in range(G):
        x=NI+g; cl.append([V('s',y,a,c) for y in range(x+1,nodes) for (a,c) in pairs[y] if x in (a,c)]+[V('o',o,x) for o in range(len(T_))])
    for g in range(G-1):
        x=NI+g
        for (a,c) in pairs[x]:
            for (d,e_) in pairs[x+1]:
                if (d,e_)<(a,c) and x not in (d,e_): cl.append([-V('s',x,a,c),-V('s',x+1,d,e_)])
    import os
    if os.environ.get('CUBE') is not None and G>0: cl.append([V('s',NI,*pairs[NI][int(os.environ['CUBE'])])])
    s=Cadical153(bootstrap_with=cl); return s.solve()
def worker(G,q): q.put(solve(G))
print(f'n={n} w={w} jobs={"+".join(JOBS)} inputs={NI} rows={R} nontrivial target classes={len(T_)}',flush=True)
import os
G0=int(os.environ.get('G0',len(T_)))
for G in range(G0,maxG+1):
    q=mp.Queue(); p=mp.Process(target=worker,args=(G,q)); t0=time.time(); p.start(); p.join(T)
    if p.is_alive(): p.terminate(); print(f' G={G} TIMEOUT {T}s',flush=True); print('RESULT unknown >=',G); break
    res=q.get(); print(f' G={G} {"SAT" if res else "UNSAT"} {time.time()-t0:.1f}s',flush=True)
    if res: print('RESULT',G); break
