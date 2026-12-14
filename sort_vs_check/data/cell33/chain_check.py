"""Checks of the step-I / step-II decomposition kill(Z(0,c)) = kill(t:=c) + kill(rest | t:=c) on every n=3 sorter family, and of the reader lemmas.
Claims tested (T = top vars, X = {A3,M3,O3} = top-column output classes, R_t = classes with a gate reading literal t, a_0 = A3, a_1 = O3):
  P0  kill(Z(0,c)) >= 6                                                   (ManyKey.layer, Lean; c=1 by duality)
  P1  M3 is never the FIRST reader of a top var;  g1 (first reader overall) not in X
  P2  kill(t:=c) >= |R_t u {a_c} u C_t(c)|                                (single-variable Lemma 1)
  P3  kill(Z(0,c)) - kill(t:=c) >= 4  for every t                         (ManyKey step II, dual for c=1)
  P4  first reader of t of AND/OR type  =>  |R_t| >= 2                    (Fac argument)
  P5  exists (t,c) with |R_t u {a_c}| >= 3  =>  kill(Z(0,c)) >= 7  (consequence of P2+P3); report families with NO such (t,c) ("thin")
usage: python3 chain_check.py [files]"""
import sys, os
import numpy as np
import c33

def run(path):
    c = c33.load(path); F = c33.Fam(c)
    if not F.is_sorter or F.n != 3: return None
    T = c33.top_vars(F); X = sorted(F.layer(0, 0)['O'])
    # order outputs by key rank: A3 is the class of the top bit of key 0 (min), O3 of key 2 (max)
    top = {k: F.gcls.get(c['outputs'][k * F.wp]) for k in range(3)}
    A3, M3, O3 = top[0], top[1], top[2]
    a = {0: A3, 1: O3}
    res = dict(file=os.path.relpath(path, os.path.join(c33.HERE, '..')), N=F.N, wp=F.wp, fails=[])
    g1 = None; order = sorted(range(F.N), key=lambda ci: F.first_gate[ci])
    for ci in order:
        if F.reads[ci] & set(T) or (F.dep[ci] & set(T)): g1 = ci; break
    res['g1_in_X'] = g1 in (A3, M3, O3)
    if res['g1_in_X']: res['fails'].append('P1:g1inX')
    thin = True; info = []
    for t in T:
        Rt = c33.reader_classes(F, t); fr = c33.first_reader(F, t)
        if fr == M3: res['fails'].append('P1:M3first')
        ty = c33.gate_type(F, fr) if fr is not None else None
        if ty == 'and' and len(Rt) < 2: res['fails'].append('P4')
        for cc in (0, 1):
            k1, dead1, img1 = c33.kill_rho(F, {t: cc})
            kz = F.layer(0, cc)['kill']
            if kz < 6: res['fails'].append('P0')
            if kz - k1 < 4: res['fails'].append(f'P3(t={t},c={cc}):{kz}-{k1}')
            Ct = {ci for ci in range(F.N) if not (F.fn[ci][np.array([i for i in range(1 << F.V)])].min() == 9)}  # placeholder
            # C_t(c): classes constant on {t=c}
            idx, trv = None, None
            r = {t: ('c', cc)}
            import lm
            idx2, _ = lm.residual_idx(F.V, r)
            Ct = {ci for ci in range(F.N) if (F.fn[ci][idx2] == F.fn[ci][idx2][0]).all()}
            lb = len(Rt | {a[cc]} | Ct)
            if k1 < lb: res['fails'].append(f'P2(t={t},c={cc}):{k1}<{lb}')
            if len(Rt | {a[cc]}) >= 3: thin = False
        info.append((t, len(Rt), ty, 'inX' if fr in (A3, M3, O3) else ''))
    res['thin'] = thin; res['info'] = info
    res['kill'] = (F.layer(0, 0)['kill'], F.layer(0, 1)['kill'])
    return res

if __name__ == '__main__':
    files = sys.argv[1:] or c33.fam_files()
    for f in files:
        try: r = run(f)
        except Exception as e: print(f, 'ERR', repr(e)); continue
        if r is None: continue
        print(f"{r['file']:40s} w={r['wp']} N={r['N']:5d} kill(Z0,c)={r['kill']} thin={r['thin']} fails={sorted(set(r['fails']))} first-readers (t,|R_t|,type,inX)={r['info']}")
