"""usage: brun.py n w [side0only] -> out/bcell_n_w.json.  For every bucket NAND circuit and every key k: per-bit prefix kills,
side 0 (bklib.analyze, with categories) and side 1 (generic), MSB first. Verification: exhaustive for N<=21 else random+ties."""
import sys, os, json, time
from bbuild import *
import bklib
from multiprocessing import Pool
n,w=int(sys.argv[1]),int(sys.argv[2]); HERE=os.path.dirname(os.path.abspath(__file__))
def Ms_side(c,k,side):
    if not hasattr(c,'nV'): c.nV=[c.M&~v for v in c.V]
    A=c.atoms(); live=c.live(); M=c.M; N=c.N
    img={x:c.tt[x] for x in list(range(N))+live}
    def cnt(im): return len({f for f in im.values() if f!=0 and f!=M and f not in A})
    Ms=[cnt(img)]
    for j in range(w):
        p=k*w+j; sh=1<<p
        if side==0: img={x:((f&c.nV[p])|((f&c.nV[p])<<sh)) for x,f in img.items()}
        else: img={x:((f&c.V[p])|((f&c.V[p])>>sh)) for x,f in img.items()}
        Ms.append(cnt(img))
    return Ms
CIRC={}
def work(a):
    name,k,side=a; c=CIRC[name]
    if side==0:
        Ms,steps=bklib.analyze(c,k); return name,k,0,Ms,[s[0] for s in steps],[s[1] for s in steps]
    Ms=Ms_side(c,k,1); return name,k,1,Ms,[Ms[j]-Ms[j+1] for j in range(w)],None
if __name__=='__main__':
    cs=[]
    for nm,b2,c in circuits(n,w)+b2json(n,w): cs.append((nm,b2.size,c))
    # drop exact duplicates (same NAND gate list)
    seen={}; uniq=[]
    for nm,b,c in cs:
        key=(tuple(map(tuple,c.gates)),tuple(c.outputs))
        if key in seen: print('dup',nm,'=',seen[key]); continue
        seen[key]=nm; uniq.append((nm,b,c))
    info={}; res=[]; t0=time.time()
    for nm,b,lz in uniq:
        t=time.time(); c=lz.build()
        ok=bklib.sorts_exh(c) if c.N<=21 else bklib.sorts_random(c)
        how='exhaustive' if c.N<=21 else 'random40000+ties(NOT exhaustive)'
        assert ok,nm
        print(nm,'B2',b,'NAND',len(c.gates),how,'%.1fs'%(time.time()-t),flush=True)
        CIRC.clear(); CIRC[nm]=c; info[nm]=dict(b2=b,nand=len(c.gates),verify=how)
        jobs=[(nm,k,side) for k in range(n) for side in (0,1)]
        with Pool(min(len(jobs),int(os.environ.get("NPROC",os.cpu_count() or 1)))) as P_: res+=P_.map(work,jobs,chunksize=1)
        print(' analysed %.1fs'%(time.time()-t),flush=True)
        CIRC.clear(); c.tt=None
    out={}
    for nm,k,side,Ms,kills,cats in res:
        out.setdefault(nm,dict(info[nm],keys={}))['keys'].setdefault(str(k),{})[f'side{side}']=dict(Ms=Ms,kills=kills,cats=cats)
    json.dump(dict(n=n,w=w,circuits=out),open(os.path.join(HERE,'out',f'bcell_{n}_{w}.json'),'w'))
    for nm,d in out.items():
        for side in (0,1):
            mins=[min(d['keys'][str(k)][f'side{side}']['kills'][j] for k in range(n)) for j in range(w)]
            print(nm,'side',side,'min over keys per j:',mins,'sum',sum(mins))
    print('analysis %.1fs'%(time.time()-t0))
