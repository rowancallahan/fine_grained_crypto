"""phi2_dissect: (b) dissection of a circuit (default: newupper/circ_3_3_N50_s4 and the (2,w) 7w-4 sorters): gate-type census, classes, rank mod V0, and
the GF(2) relations (kernel) among non-output classes mod V0, printed as sets of gate indices (with op types), plus which relations involve AND-type gates only.
usage: python3 phi2_dissect.py [files...]"""
import sys, os, json, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, phi_lib as P, phi2_meas as M
NU = os.path.join(HERE, '..', 'newupper')
def kind(op):
    s = sum(op)
    return 'AND' if s in (1, 3) else ('XOR' if s == 2 and op[0] != op[1] else ('LIN' if s in (0, 4) else 'LIN'))  # AND-type: 1 or 3 ones
def dis(path, show=True):
    c = P.norm_circ(json.load(open(path))); n, w = c['n'], c['w']; V = n * w
    cols, m, free = P.evaluate(c); ai = P.asint
    ones = ai(np.ones(1 << m, dtype=np.uint8))
    B0 = M.reducer([ones] + [ai(cols[v]) for v in range(V)])
    outk = {P.nkey(cols[o]) for o in c['outputs']}
    triv = {P.nkey(np.zeros_like(cols[0]))} | {P.nkey(cols[v]) for v in range(V)}
    cls = {}; rows = []
    for gi, (a, b, op) in enumerate(c['gates']):
        k = P.nkey(cols[V + gi]); t = kind(op)
        if k in triv: rows.append((gi, t, 'trivial/dup-of-input')); continue
        if k in cls: rows.append((gi, t, f'dup of gate {cls[k]}')); continue
        cls[k] = gi; rows.append((gi, t, 'OUT' if k in outk else 'non-out'))
    tot = len(c['gates']); nand = sum(1 for r in rows if r[1] == 'AND'); 
    no = [(gi, kind(c['gates'][gi][2])) for k, gi in cls.items() if k not in outk]
    # relations among non-output classes mod V0: Gaussian elimination tracking combinations
    vec = [(M.red(B0, ai(cols[V + gi])), 1 << i) for i, (gi, t) in enumerate(no)]
    basis = {}; rel = []
    for v, tag in vec:
        while v:
            h = v.bit_length(); b = basis.get(h)
            if b is None: basis[h] = (v, tag); break
            v ^= b[0]; tag ^= b[1]
        if v == 0: rel.append(tag)
    print(f"{os.path.basename(path)}: gates={tot} AND-type gates={nand} distinct classes={len(cls)} outputs={len({k for k in cls if k in outk})} non-out={len(no)} "
          f"(AND-type {sum(1 for _,t in no if t=='AND')}, XOR-type {sum(1 for _,t in no if t=='XOR')}) rank mod V0={len(basis)} (natural 2wC = {2*w*(2*n-3)})")
    for tag in rel:
        mem = [no[i] for i in range(len(no)) if tag >> i & 1]
        print('   relation among non-out classes mod V0:', mem)
    if show:
        dup = [r for r in rows if r[2] not in ('non-out', 'OUT')]
        print('   trivial/duplicate gates:', dup)
        print('   AND-type gate classes (index: role, inputs wires):', [(gi, r[2], c['gates'][gi][:2]) for gi, r in enumerate(rows) if r[1] == 'AND'])
    return rel
if __name__ == '__main__':
    fs = sys.argv[1:] or [os.path.join(NU, f) for f in ('circ_3_3_N50_s4.json', 'circ_2_3_N17_s1.json', 'circ_2_4_N24_s1.json', 'circ_2_5_N31_s11.json')]
    for f in fs: dis(f)
