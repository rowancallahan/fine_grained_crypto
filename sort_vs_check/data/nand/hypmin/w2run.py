"""w=2 whole-key model. usage: w2run.py n hyp K0 K1 tmo dlist(comma)  -- per K: SAT/UNSAT of 'drop <= d' for each d
hyp: min (block 1), min+2nd (blocks 1,2), all (all n+1 blocks), top (block n+1 only)"""
import sys, time
import hypmin2 as H
n, name, K0, K1, tmo = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
ds = [int(x) for x in sys.argv[6].split(',')]
H.NV = 2*(n+1)
B = H.sorter_outputs(n)
sel = {'min': [0], 'min+2nd': [0, 1], 'all': list(range(n+1)), 'top': [n], 'min+2nd+3rd':[0,1,2]}[name]
A = H.atoms(n); atomt = {tuple(v) for v in A.values()}
req = []
for r in sel:
    for t in B[r]:
        if tuple(t) not in atomt and t not in req: req.append(t)
print(name, 'n=%d' % n, 'required non-atom outputs:', len(req), flush=True)
for K in range(K0, K1+1):
    row = []
    for d in ds:
        t0 = time.time(); st, tabs = H.solve(n, K, d, req, None, tmo)
        row.append('d<=%d:%s(%.0fs)' % (d, st, time.time()-t0))
        if st == 'SAT':
            row.append('real=%d' % H.drop_of(n, tabs)); 
            open('w2fam_%s_n%d_K%d_d%d.txt' % (name.replace('+','_'), n, K, d), 'w').write('\n'.join(''.join(map(str, t)) for t in tabs))
            break
    print(name, 'n=%d K=%d' % (n, K), ' '.join(row), flush=True)
