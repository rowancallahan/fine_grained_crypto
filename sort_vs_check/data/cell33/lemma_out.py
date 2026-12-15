"""Numerical test of the intermediate claims of the first-output argument (PROOF.md section 5), on every n=3 sorter family.
o* = first (in gate order) of the three top-column outputs A3,M3,O3 (classes of the top bit of output key 0,1,2).
(a) o* reads no top literal (needed by the argument; in thin families it is a theorem, here it is just reported).
(b) AND/OR-type gate:  both inputs are constant on Q_c for the c with  gate-value(Q_c) = 1 (AND-type) / 0 (OR-type); inputs are members (not literals).
(c) XOR-type gate:     the two input images under rho_c are equal up to complement for BOTH c; the later input u is non-new (in D_c) for both c,
                       u not in X, and u is not the first reader of any top var.
(d) Fact 4 test: every class reading two top literals has another reader of one of them (|R_x u R_y| >= 2).
usage: python3 lemma_out.py [files]"""
import sys, os
import numpy as np
import c33, lm
import chain_check

def run(path):
    c = c33.load(path); F = c33.Fam(c); V = F.V
    if not F.is_sorter or F.n != 3: return None
    T = set(c33.top_vars(F)); wp = F.wp
    outc = [F.gcls.get(c['outputs'][k * wp]) for k in range(3)]
    X = {x for x in outc if x is not None}
    msgs = []
    first = {t: c33.first_reader(F, t) for t in T}
    # (d)
    for ci in range(F.N):
        rs = F.reads[ci] & T
        if len(rs) == 2:
            others = set()
            for t in rs: others |= c33.reader_classes(F, t)
            if others <= {ci}: msgs.append(f'FACT4 violated at class {ci}')
    ostar = min(X, key=lambda ci: F.first_gate[ci]); w = F.first_gate[ostar]
    op, a, b = c['gates'][w - V]; s = sum(op)
    typ = 'xor' if (s == 2 and op[0] == op[3] and op[1] == op[2] and op[0] != op[1]) else ('and' if s in (1, 3) else 'other')
    info = {'type': typ, 'reads_top': bool(F.reads[ostar] & T)}
    thin = chain_check.run(path)['thin']; info['thin'] = thin
    if info['reads_top']: return dict(info=info, msgs=msgs, ok=True, skipped=True)
    for cc in (0, 1):
        idx, trv = F.item_img(0, cc)
        L = F.layer(0, cc); C = L['C']
        D = set(c33.kill_rho(F, {t: cc for t in T})[1])
        def img(x):
            col = np.array(F.cols[x] if x >= 0 else np.zeros(F.R, np.uint8), np.uint8)
            return col[idx]
        pa, pb = img(a), img(b)
        outv = img(w)   # o' on Q_c (constant)
        e = int(outv[0])
        if typ == 'and':
            forced = (e == 1) if s == 1 else (e == 0)
            if forced:
                for x in (a, b):
                    if not (img(x) == img(x)[0]).all(): msgs.append(f'AND/OR: input {x} not const on Q_{cc} though forced')
                    if x < V or F.gcls.get(x) is None: msgs.append(f'AND/OR: input {x} is a literal/trivial (c={cc})')
                if thin:
                    Rall = set().union(*[c33.reader_classes(F, t) for t in T])
                    if not (C - X - Rall): msgs.append(f'THIN: no extra class in C(c={cc}) \\ (X u R) although c is the forced constant')
        elif typ == 'xor':
            if not ((pa == pb).all() or (pa != pb).all()): msgs.append(f'XOR: inputs not equal up to complement on Q_{cc}')
            ca, cb = F.gcls.get(a), F.gcls.get(b)
            mem = [x for x in (ca, cb) if x is not None]
            if mem:
                u = max(mem, key=lambda ci: F.first_gate[ci])
                if u not in D: msgs.append(f'XOR: later input {u} not in D_{cc}')
                if u in X: msgs.append('XOR: later input in X')
                if u in first.values(): msgs.append(f'XOR: later input {u} is a first reader (c={cc})')
    return dict(info=info, msgs=msgs, ok=not msgs, skipped=False)

if __name__ == '__main__':
    files = sys.argv[1:] or c33.fam_files()
    nbad = 0; cnt = {}
    for f in files:
        try: r = run(f)
        except Exception as e: print(f, 'ERR', repr(e)); continue
        if r is None: continue
        rel = os.path.relpath(f, os.path.join(c33.HERE, '..'))
        key = (r['info']['type'], r['info']['reads_top']); cnt[key] = cnt.get(key, 0) + 1
        print(f"{rel:46s} thin={r['info']['thin']!s:5s} o*-gate={r['info']['type']:5s} reads_top={r['info']['reads_top']!s:5s} {'SKIP(o* reads a top literal)' if r.get('skipped') else ('ok' if r['ok'] else 'FAIL')} {r['msgs']}")
        if not r['ok'] or r['msgs']: nbad += 1
    print('summary (type, o*_reads_top): count', cnt, '| files with a failed check:', nbad)
