"""EIGHT numerics 3 (R1, Claim-B branch): does the two-key 5-kill step (TwoKeyFive: lemma_K, step5_of_K4, step5_of_unmasked) transfer to
"two free tops (p,q) in S' = S|a:=c" of a 3-key sorter family?  For every n=3 sorter family F, every top a and c:
  S' = image family under a:=c ; N1 = N(S'); kill_a = N - N1 ; (p,q) = the other two tops.
  C  = non-trivial classes of S' that are functions of (p,q) alone ;  g = first non-Sym2(p,q) non-trivial gate of S' (canonical order);
  K  = C u {g}; reads(g) = tops among (p,q) read as literal by g ; t_g one of them.
  checks: (K1) kill(S' -> t_g:=c) >= |K|   (lemma_K, both choices of t_g if g reads both)
          (K2) hm/hM: S' contains the AND/OR of (p,q)  (images of M3/O3 for c=0, A3/M3 for c=1)
          (K3) stepII := kill(Z(0,c)) - kill_a  >= 4 (last_two) and  >= 5 (the target, 'F5')
          case |K|>=4 or step-2-after-t_g kill >= 2 (unmasked)  => F5 is PROVED by TwoKeyFive's argument (generic lemmas); report if stepII<5 there (would be a bug)
          open case = |K| = 3 and kill(S'|t_g:=c -> t':=c) = 1 (masked): report all instances, g type (xor/and/other), whether v (other input) is independent of (p,q), stepII.
usage: python3 eight_r1.py [files]"""
import sys, os, glob
import numpy as np
import c33, kf

def tt_sub(f, V, rho):
    x = np.arange(1 << V)
    for v, b in rho.items():
        m = 1 << (V - 1 - v); x = (x & ~m) | (m if b else 0)
    return f[x]
def tt_swap(f, V, p, q):
    x = np.arange(1 << V); bp = (x >> (V - 1 - p)) & 1; bq = (x >> (V - 1 - q)) & 1
    d = bp ^ bq; x = x ^ (d << (V - 1 - p)) ^ (d << (V - 1 - q)); return f[x]
def depends(f, V, v):
    x = np.arange(1 << V); return bool((f != f[x ^ (1 << (V - 1 - v))]).any())
def key(f): return np.packbits(f ^ f[0]).tobytes()

def analyse(path):
    c = c33.load(path); F = c33.Fam(c)
    if not F.is_sorter or F.n != 3: return []
    V, wp = F.V, F.wp; T = c33.top_vars(F); cols = [np.array(x, np.uint8) for x in F.cols]
    X = [cols[v] for v in range(V)]
    atoms = {key(x) for x in X} | {key(np.zeros(1 << V, np.uint8))}
    nG = len(c['gates']); N = F.N
    top = {k: F.gcls.get(c['outputs'][k * wp]) for k in range(3)}
    out = []
    def classes(img):
        return {key(img[V + t]) for t in range(nG) if key(img[V + t]) not in atoms}
    for a_ in T:
        p, q = [t for t in T if t != a_]
        for cc in (0, 1):
            img = [tt_sub(cols[w], V, {a_: cc}) for w in range(V + nG)]
            S1 = classes(img); N1 = len(S1)
            kill_a = N - N1
            kz = F.layer(0, cc)['kill']; stepII = kz - kill_a
            imgZ = [tt_sub(cols[w], V, {t: cc for t in T}) for w in range(V + nG)]
            # C and g
            C = set()
            for t in range(nG):
                f = img[V + t]; k = key(f)
                if k in atoms or k in C: continue
                if not any(depends(f, V, v) for v in range(V) if v not in (p, q)): C.add(k)
            hm = any(key(X[p] & X[q]) == k or key(X[p] | X[q]) == k for k in S1)  # at least one of AND/OR present (as classes ~)
            andk, ork = key(X[p] & X[q]), key(X[p] | X[q])
            hmM = andk in S1 and ork in S1
            g = None; gk = None
            for t in range(nG):
                f = img[V + t]; k = key(f)
                if k in atoms: continue
                if not (tt_swap(f, V, p, q) == f).all(): g = t; gk = k; break
            rec = dict(file=os.path.relpath(path, os.path.join(c33.HERE, '..')), wp=wp, a=a_, c=cc, N=N, kill_a=kill_a, kz=kz, stepII=stepII, hmM=hmM, nC=len(C))
            if g is None: rec['g'] = None; out.append(rec); continue
            op, ia, ib = c['gates'][g]
            ty = 'xor' if (sum(op) == 2 and op[0] == op[3] and op[1] != op[0]) else ('and' if sum(op) in (1, 3) else 'other')
            def lit(w):
                k = key(img[w]); 
                for v in (p, q):
                    if k == key(X[v]): return v
                return None
            lits = [lit(ia), lit(ib)]; reads = sorted({l for l in lits if l is not None})
            K = C | {gk}; kK = len(K)
            rec.update(g=g, gty=ty, reads=reads, K=kK, gin_C=(gk in C))
            ok1 = {}
            for tg in reads or [p, q]:
                tp = q if tg == p else p
                img2 = [tt_sub(img[w], V, {tg: cc}) for w in range(V + nG)]
                S2 = classes(img2); k2 = N1 - len(S2)
                img3 = [tt_sub(img2[w], V, {tp: cc}) for w in range(V + nG)]
                S3 = classes(img3); k3 = len(S2) - len(S3)
                ok1[tg] = (k2, k3)
            rec['step'] = ok1
            # other input v of the reading gate: depends on p,q?
            if len(reads) == 1:
                vin = ib if lits[0] is not None else ia
                rec['v_dep_pq'] = any(depends(img[vin], V, v) for v in (p, q))
            out.append(rec)
    return out

if __name__ == '__main__':
    files = sys.argv[1:] or c33.fam_files()
    if not sys.argv[1:]:
        files += sorted(glob.glob(os.path.join(c33.HERE, 'circuits', '*.json'))) + [os.path.join(c33.HERE, f'machine_sort_3_{w}.json') for w in (2, 3)]
    tot = dict(n=0, hmM_fail=0, K1_fail=0, s4_fail=0, s5_fail=0, s5_fail_proved_case=0, open=0, open_s5_fail=0, thin=0, nog=0)
    minII = 10**9; minII_open = 10**9; bad = []
    for f in files:
        try: recs = analyse(f)
        except Exception as e: print(f, 'ERR', repr(e)); continue
        for r in recs:
            tot['n'] += 1
            if r['stepII'] < 4: tot['s4_fail'] += 1; bad.append(('stepII<4', r))
            if r['stepII'] < 5: tot['s5_fail'] += 1
            minII = min(minII, r['stepII'])
            if not r['hmM']: tot['hmM_fail'] += 1
            if r.get('g') is None: tot['nog'] += 1; continue
            if r['K'] == 3: tot['thin'] += 1
            for tg, (k2, k3) in r['step'].items():
                if k2 < r['K']: tot['K1_fail'] += 1; bad.append(('K1', tg, r))
            # proved case: |K|>=4, or unmasked (some t_g with k3 >= 2)
            unm = any(k3 >= 2 for (k2, k3) in r['step'].values())
            if (r['K'] >= 4 or unm):
                if r['stepII'] < 5: tot['s5_fail_proved_case'] += 1; bad.append(('proved-case<5', r))
            else:
                tot['open'] += 1; minII_open = min(minII_open, r['stepII'])
                if r['stepII'] < 5: tot['open_s5_fail'] += 1
                print('OPEN', r['file'], 'a', r['a'], 'c', r['c'], 'K', r['K'], 'g', r['gty'], 'reads', r['reads'], 'v_dep_pq', r.get('v_dep_pq'), 'step', r['step'], 'stepII', r['stepII'], 'kill_a', r['kill_a'])
    print('SUMMARY', tot, 'min stepII over all', minII, 'min stepII over open-case instances', minII_open)
    for b in bad[:10]: print('BAD', b)
