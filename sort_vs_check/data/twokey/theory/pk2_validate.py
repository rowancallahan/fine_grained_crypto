import sys, os, json
sys.path.insert(0,'.'); sys.path.insert(0,'../../keyfix')
import pk2_lib as L, phi
# gadget w=1
AND=(0,0,0,1); OR=(0,1,1,1); XOR=(0,1,1,0)
g=[(XOR,0,1),(XOR,0,2),(AND,3,4),(XOR,5,0),(XOR,3,2),(AND,6,7),(OR,6,7)]
C=L.Ctx(3,1); print("gadget", C.eval(g))
# validate against phik_zero on newupper + others
import glob
root='../../'
for fn in sorted(glob.glob(root+'twokey/newupper/circ_3_3*.json')+glob.glob(root+'twokey/newupper/hit_3_3_N5[01]*.json')+glob.glob(root+'keyfix/adv_sem_3_2_best.json')+glob.glob(root+'keyfix/adv_3_2_*.json')):
    c=phi.load(fn)
    if not c or c['n']<3: continue
    B=phi.build(c)
    if not phi.exact_sorter(B): print('skip',fn); continue
    I0=phi.base(B); ref=[]
    for k in range(c['n']):
        for val in (0,(1<<c['w'])-1):
            I1,M,fx=phi.restrict(B,k,val); ref.append(phi.rl_noout(B,I0,M,fx)[0])
    C=L.Ctx(c['n'],c['w']); T=C.tables([(op,a,b) for op,a,b in c['gates']])
    # full wire set (no cone) for comparing
    r=C.rls(T,set(range(C.V,len(T))))
    print(os.path.basename(fn), ref==r, max(ref), max(r))
