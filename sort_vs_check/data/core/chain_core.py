"""Exact B2 minimum (outputs up to complement, literal/constant outputs free) of an arbitrary
multi-output function given as a Python callable on input bit lists. Encoding as jobs_sat.py
(normal nondegenerate gates, every gate read or an output, canonical order); ascending sizes."""
import time, multiprocessing as mp
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
def targets(NI, func):
    rows=[[(r>>(NI-1-i))&1 for i in range(NI)] for r in range(1<<NI)]
    outs=[func(x) for x in rows]
    nz=lambda c: tuple(c) if c[0]==0 else tuple(1-x for x in c)
    lits={nz([x[i] for x in rows]) for i in range(NI)}
    T=[]
    for k in range(len(outs[0])):
        c=nz([o[k] for o in outs])
        if len(set(c))>1 and c not in lits and c not in T: T.append(c)
    return rows,T
def solve(NI,rows,T,G):
    R=len(rows); pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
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
    for o,col in enumerate(T):
        sel=[V('o',o,x) for x in range(NI,nodes)]
        if not sel: return False
        cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        for x in range(NI,nodes):
            for r in range(R): cl.append([-V('o',o,x), val(r,x) if col[r] else -val(r,x)])
    for g in range(G):
        x=NI+g; cl.append([V('s',y,a,c) for y in range(x+1,nodes) for (a,c) in pairs[y] if x in (a,c)]+[V('o',o,x) for o in range(len(T))])
    for g in range(G-1):
        x=NI+g
        for (a,c) in pairs[x]:
            for (d,e_) in pairs[x+1]:
                if (d,e_)<(a,c) and x not in (d,e_): cl.append([-V('s',x,a,c),-V('s',x+1,d,e_)])
    return Cadical153(bootstrap_with=cl).solve()
def _w(NI,rows,T,G,q): q.put(solve(NI,rows,T,G))
def mincost(NI, func, maxG=30, T=300):
    rows,Tg=targets(NI,func)
    if not Tg: return 0
    for G in range(len(Tg),maxG+1):
        q=mp.Queue(); p=mp.Process(target=_w,args=(NI,rows,Tg,G,q)); p.start(); p.join(T)
        if p.is_alive(): p.terminate(); return ('>=',G)
        if q.get(): return G
    return ('>',maxG)

def targets_rows(NI, rows, outs):
    """rows: input bit lists (only care rows); outs: per-row output lists, None = don't care.
    Output columns are matched up to complement only if no don't-cares; with don't-cares the
    gate must equal the column or its complement on the care entries."""
    T=[]
    for k in range(len(outs[0])):
        col=tuple(o[k] for o in outs)
        care=[r for r in range(len(rows)) if col[r] is not None]
        vals=[col[r] for r in care]
        if len(set(vals))<=1: continue
        lit=False
        for i in range(NI):
            iv=[rows[r][i] for r in care]
            if iv==vals or iv==[1-v for v in vals]: lit=True
        if lit: continue
        if col not in T: T.append(col)
    return T
def solve_dc(NI,rows,T,G):
    """like solve but targets may contain None; each output = some gate or its complement."""
    R=len(rows); pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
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
    for o,col in enumerate(T):
        sel=[V('o',o,x,pol) for x in range(NI,nodes) for pol in (0,1)]
        if not sel: return False
        cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        for x in range(NI,nodes):
            for pol in (0,1):
                for r in range(R):
                    if col[r] is None: continue
                    cl.append([-V('o',o,x,pol), val(r,x) if col[r]^pol else -val(r,x)])
    for g in range(G):
        x=NI+g; cl.append([V('s',y,a,c) for y in range(x+1,nodes) for (a,c) in pairs[y] if x in (a,c)]+[V('o',o,x,p) for o in range(len(T)) for p in (0,1)])
    for g in range(G-1):
        x=NI+g
        for (a,c) in pairs[x]:
            for (d,e_) in pairs[x+1]:
                if (d,e_)<(a,c) and x not in (d,e_): cl.append([-V('s',x,a,c),-V('s',x+1,d,e_)])
    return Cadical153(bootstrap_with=cl).solve()
def _wdc(NI,rows,T,G,q): q.put(solve_dc(NI,rows,T,G))
def mincost_rows(NI, rows, outs, G0=None, maxG=40, T=600, log=print):
    Tg=targets_rows(NI,rows,outs)
    if not Tg: return 0
    for G in range(G0 or len(Tg), maxG+1):
        t0=time.time(); q=mp.Queue(); p=mp.Process(target=_wdc,args=(NI,rows,Tg,G,q)); p.start(); p.join(T)
        if p.is_alive(): p.terminate(); log(f'  G={G} TIMEOUT {T}s'); return ('>=',G)
        r=q.get(); log(f'  G={G} {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s')
        if r: return G
    return ('>',maxG)
