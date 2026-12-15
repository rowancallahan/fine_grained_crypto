"""EIGHT numerics 2 (R2, THETA branch): candidate 'pigeonhole on the three top outputs'.
For an n=3 sorter family F: tops T, X = top-column output classes {A3,M3,O3}, R = classes with a gate reading a top literal, D_c = classes dying under
Z(0,c) in canonical order (exact kill), C(c) = classes constant on Q_c.  For each o in X take its canonical gate o = op(p,q) and the side c_o(s) of Lemma O:
  AND-type (1 one): c with gate value 1 on Q_c;  OR-type (3 ones): c with gate value 0 on Q_c;  XOR-type: both c.
Lemma O: the (non-literal) inputs of o lie in C(c_o) (AND/OR) resp. one input has image = +-other (XOR).  Pigeonhole: three outputs, two sides => some c has >= 2 outputs
giving an input there.  Candidate lemma L8: for some c the set U_c = {inputs of the o in X with c in sides(o)} \\ (X u R), after replacing members of R∩C(c) by their
'mask' input v (Lemma U chain), has >= 2 elements.   Output per family: THETA flag, |D_c|, |X u R|, |D_c \\ (X u R)|, |C(c) \\ (X u R)|, |U_c|, |Ends_c|.
usage: python3 eight_r2.py [files]"""
import sys, os
import numpy as np
import c33

def gate_inputs(F, w):
    _, a, b = F.c['gates'][w - F.V]; return a, b

def cls_of_wire(F, w):
    """class id of wire, or ('lit', v) for literal alias, or None (constant / unknown)"""
    if w in F.gcls: return F.gcls[w]
    if w in F.alias: return ('lit', F.alias[w])
    return None

def analyse(path):
    c = c33.load(path); F = c33.Fam(c)
    if not F.is_sorter or F.n != 3: return None
    V, wp = F.V, F.wp
    T = c33.top_vars(F); Tset = set(T)
    top = {k: F.gcls.get(c['outputs'][k * wp]) for k in range(3)}
    A3, M3, O3 = top[0], top[1], top[2]; X = {A3, M3, O3}
    R = set(); Rt = {}
    for t in T:
        Rt[t] = c33.reader_classes(F, t); R |= Rt[t]
    a = {0: A3, 1: O3}
    theta = all(len(Rt[t] | {a[cc]}) <= 2 for t in T for cc in (0, 1))
    res = dict(file=os.path.relpath(path, os.path.join(c33.HERE, '..')), wp=wp, N=F.N, theta=theta, per_c={})
    order = sorted(range(F.N), key=lambda ci: F.first_gate[ci])
    for cc in (0, 1):
        k, dead, imgs = c33.kill_rho(F, {t: cc for t in T})
        idx, _ = F.item_img(0, cc)
        Cc = {ci for ci in range(F.N) if (F.fn[ci][idx] == F.fn[ci][idx][0]).all()}
        res['per_c'][cc] = dict(kill=k, D=dead, C=Cc)
    # per-output info
    info = {}
    for name, o in (('A3', A3), ('M3', M3), ('O3', O3)):
        w = F.first_gate[o]; op, p, q = c['gates'][w - V]; s = sum(op)
        ty = 'xor' if (s == 2 and op[0] == op[3] and op[1] != op[0]) else ('and' if s == 1 else ('or' if s == 3 else 'other'))
        sides = set()
        for cc in (0, 1):
            idx, _ = F.item_img(0, cc); col = np.array(F.cols[w], np.uint8)[idx]
            if ty == 'xor': sides.add(cc)
            elif ty == 'and' and col.all(): sides.add(cc)
            elif ty == 'or' and not col.any(): sides.add(cc)
        ins = [cls_of_wire(F, p), cls_of_wire(F, q)]
        info[name] = dict(cls=o, ty=ty, sides=sides, ins=ins, lit_top=[i for i in ins if isinstance(i, tuple) and i[1] in Tset])
    res['info'] = info
    # U_c and Ends_c
    def mask_input(r):
        """for a class r that is a first/any reader of a top: the other input class of its canonical gate (None if literal/const)"""
        w = F.first_gate[r]; _, p, q = c['gates'][w - V]
        for x, y in ((p, q), (q, p)):
            if x in F.alias and F.alias[x] in Tset: return cls_of_wire(F, y)
        return 'nolit'
    for cc in (0, 1):
        U = set()
        for name, d in info.items():
            if cc in d['sides']:
                for i in d['ins']:
                    if isinstance(i, int): U.add(i)
        Ends = set()
        for u in U:
            seen = 0
            while isinstance(u, int) and u in R and u in res['per_c'][cc]['C'] and seen < 20:
                u = mask_input(u); seen += 1
            if isinstance(u, int): Ends.add(u)
        XR = X | R
        pc = res['per_c'][cc]
        pc.update(U=U, Ends=Ends, XR=XR, extraD=pc['D'] - XR, extraC=pc['C'] - XR, Uout=U - XR, Endsout=Ends - XR)
    return res

if __name__ == '__main__':
    files = sys.argv[1:] or c33.fam_files()
    import glob
    if not sys.argv[1:]:
        files += sorted(glob.glob(os.path.join(c33.HERE, 'circuits', '*.json'))) + [os.path.join(c33.HERE, f'machine_sort_3_{w}.json') for w in (2, 3)]
    mins = {}
    for f in files:
        try: r = analyse(f)
        except Exception as e: print(f, 'ERR', repr(e)); continue
        if r is None: continue
        d = r['info']
        sides = {k: (v['ty'], sorted(v['sides']), 'toplit' if v['lit_top'] else '') for k, v in d.items()}
        # pigeonhole c: side with >= 2 outputs
        cnt = {cc: sum(1 for v in d.values() if cc in v['sides']) for cc in (0, 1)}
        line = f"{r['file']:44s} w={r['wp']} N={r['N']:5d} {'THETA' if r['theta'] else 'nonth'} out={sides} |"
        for cc in (0, 1):
            p = r['per_c'][cc]
            line += f" c{cc}: D={len(p['D'])} XuR={len(p['XR'])} D-XR={len(p['extraD'])} C-XR={len(p['extraC'])} U-XR={len(p['Uout'])} Ends-XR={len(p['Endsout'])};"
        print(line)
        key = ('THETA' if r['theta'] else 'nonth')
        for cc in (0, 1):
            p = r['per_c'][cc]
            for nm, val in (('D-XR', len(p['extraD'])), ('C-XR', len(p['extraC'])), ('Ends-XR', len(p['Endsout'])), ('Ends-XR@pigeon', len(p['Endsout']) if cnt[cc] >= 2 else None)):
                if val is None: continue
                kk = (key, nm)
                if kk not in mins or val < mins[kk][0]: mins[kk] = (val, r['file'], cc)
    for kk, v in sorted(mins.items()): print('MIN', kk, v)
