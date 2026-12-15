"""phi_tsa: does the TS-A set at the top layer (j=0, Z_c: all n tops := c) give a Phi drop?  For each family and side c compute
R (classes whose first gate reads a top literal), X (top output classes), P_c (Lemma-O inputs of the non-reader top outputs; same rules as twosided.py),
the class-count kill, T = (R u P_c) \\ (ALL output classes) (the non-output members: only these can lose RANK; output classes of other layers stay outputs),
rank(T mod span(1,inputs)), the rank of the AND-type members of T, the rank loss rl_noout of Z(0,c), and the Phi drop = n + rl_noout + slack.
usage: python3 phi_tsa.py [names...]"""
import sys, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P, phi_run

def analyse(c):
    n, w = c['n'], c['w']; V = n * w
    base = P.phi_full(c); cols = base['_cols']
    tops = [i * w for i in range(n)]; topn = {P.nkey(cols[t]) for t in tops}
    triv = {P.nkey(np.zeros_like(cols[0]))} | {P.nkey(cols[v]) for v in range(V)}
    outcls = {P.nkey(cols[o]) for o in c['outputs']} - triv
    Xc = {P.nkey(cols[c['outputs'][i * w]]) for i in range(n)} - triv
    first = {}; order = []
    for gi in range(len(c['gates'])):
        k = P.nkey(cols[V + gi])
        if k in triv or k in first: continue
        first[k] = gi; order.append(k)
    def reader(gi):
        a, b, op = c['gates'][gi]
        return (a >= 0 and P.nkey(cols[a]) in topn) or (b >= 0 and P.nkey(cols[b]) in topn)
    R = {k for k in order if reader(first[k])}
    allpts = np.arange(1 << V)
    res = []
    for cc in (0, 1):
        sel = np.ones(1 << V, bool)
        for t in tops: sel &= (cols[t] == cc)
        pt = int(np.argmax(sel))
        Pc = set()
        for o in Xc:
            gi = first[o]; a, b, op = c['gates'][gi]
            if reader(gi): continue
            s1 = sum(op); ins = [(w_, P.nkey(cols[w_])) for w_ in (a, b) if w_ >= V]
            if s1 == 2 and op in ((0, 1, 1, 0), (1, 0, 0, 1)):
                if ins: Pc.add(max(ins)[1])
            elif s1 in (1, 3):
                va = 1 if s1 == 1 else 0
                if int(cols[V + gi][pt]) == va:
                    for _, k in ins: Pc.add(k)
        # P for XOR-type applies to both sides, AND/OR only active side: handled above per cc
        ld = P.layer_drop(c, 0, cc, base)
        T = (R | Pc) - outcls
        Wd = P.span_dim([cols[v] for v in range(V)], V)
        rT = P.span_dim([cols[v] for v in range(V)] + [cols[V + first[k]] for k in T], V) - Wd
        isand = lambda k: sum(c['gates'][first[k]][2]) in (1, 3)
        Ta = [k for k in T if isand(k)]
        rTa = P.span_dim([cols[v] for v in range(V)] + [cols[V + first[k]] for k in Ta], V) - Wd
        res.append(dict(c=cc, R=len(R), X=len(Xc), P=len(Pc - R - Xc), RXP=len(R | Xc | Pc), T=len(T), rankT=rT, Tand=len(Ta), rankTand=rTa, rl=ld['rl'], drop=ld['drop'], bound=ld['bound']))
    return base, res

if __name__ == '__main__':
    fl = dict(phi_run.fams(12)); names = sys.argv[1:] or ['nat_xor_2_3', 'nat_prefix_2_3', 'nat_mux_2_3', 'nat_xor_3_3', 'nat_mux_3_3', 'nat_prefix_3_3', 'nat_xor_4_2', 'nat_xor_4_3', 'rank_3_3', 'mach_2_3', 'mach_3_3', 'mach_4_3', 'new_2_3_N17_s1', 'new_3_3_N50_s4', 'bz_3_3_1', 'bz_4_3_1', 'circuits/hls_3_3_top_s10']
    print('name n w Phi | per side c: |R u X u P_c| (TS-A kill >= 2n+1)  |T| rank(T) | AND-type in T, their rank | rl_noout  Phi-drop (n+rl)')
    for nm in names:
        if nm not in fl: continue
        d = fl[nm]; c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
        base, res = analyse(c)
        print(f"{nm:26s} n={c['n']} w={c['w']} Phi={base['Phi']:3d} 2n+1={2*c['n']+1} 5n-6={5*c['n']-6} | " + ' | '.join(f"c={r['c']}: RXP={r['RXP']} T={r['T']} rkT={r['rankT']} Tand={r['Tand']} rkTand={r['rankTand']} rl={r['rl']} drop={r['drop']}" for r in res), flush=True)
