"""usage: scan.py mode n hyp Kmax tmo   mode: w2 (whole 2-bit key removed, M drop) | pair (two 1-bit keys := 0, strict deaths)
Per K: feasibility (d=K), then descend: find family, take its real value v, ask value<=v-1 until UNSAT/TIMEOUT. Prints min found per K."""
import sys, time
import hypmin2 as H
mode, n, name, Kmax, tmo = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
strict = mode == 'pair'
if mode == 'w2':
    H.NV = 2*(n+1); B = H.sorter_outputs(n)
    sel = {'min': [0], 'min+2nd': [0, 1], 'all': list(range(n+1)), 'top': [n], 'min+2nd+3rd': [0, 1, 2]}[name]
    reqf = [t for r in sel for t in B[r]]
else:
    H.NV = n+2; P = 1 << H.NV
    thr = lambda r: [1 if bin(p).count('1') >= r else 0 for p in range(P)]
    T = {r: thr(r) for r in range(1, n+3)}
    reqf = {'min': [T[n+2]], 'min2': [T[n+2], T[n+1]], 'min3': [T[n+2], T[n+1], T[n]], 'all': [T[r] for r in range(1, n+3)]}[name]
A = H.atoms(n); at = {tuple(v) for v in A.values()}
req = []
for t in reqf:
    if tuple(t) not in at and t not in req: req.append(t)
P = 1 << H.NV; ev = [p for p in range(P) if p & 3 == 0]
atres = {tuple(A[a][p] for p in ev) for a in A if a not in ('v0', 'v1')} | {tuple([0]*len(ev))}
def value(tabs):
    if strict: return sum(1 for t in tabs if tuple(t[p] for p in ev) in atres)
    return H.drop_of(n, tabs)
print(mode, name, 'n=%d' % n, 'required non-atom outputs', len(req), flush=True)
for K in range(1, Kmax+1):
    t0 = time.time(); st, tabs = H.solve(n, K, K, req, None, tmo, strict=strict)
    if st != 'SAT':
        print('K=%d feasibility %s (%.0fs)' % (K, st, time.time()-t0), flush=True); continue
    v = value(tabs); best = tabs; final = 'proved-min'
    while v > 0:
        st, t2 = H.solve(n, K, v-1, req, None, tmo, strict=strict)
        if st == 'SAT': best = t2; v = value(t2)
        else: final = 'UNSAT below' if st == 'UNSAT' else 'TIMEOUT below (not proved)'; break
    print('K=%d min value %d (%s) %.0fs fam=%s' % (K, v, final, time.time()-t0, [''.join(map(str, t)) for t in best]), flush=True)
