r"""Strategy 2, mid thresholds (3 <= k <= n-2) and the 'absorbing reader' dead end.
For each thr_k and active side c* of its canonical gate, classify each non-literal input u:
  abs   : u in R and u = op(+-t, v) AND-type with t's value on Q_c* absorbing (u constant on Q_c* for free)  -> contributes nothing
  X     : u is a threshold
  neut  : u in R, reader whose literal is neutral at c* or XOR-type: v is forced constant on Q_c*; follow the chain
  new   : u not in R u X
Chain terminal types: abs / X / new / lit (v is a top literal).
usage: python3 strat2_mid.py files"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strat2_lemmaO import *

def reader_info(F, m, cc):
    """for a reader class m, canonical gate reads top literal; returns ('abs',) or ('pass', other_input_kind)"""
    kind, op, a, b = F.kind(m); ins = [F.inkind(a), F.inkind(b)]
    for j, i in enumerate(ins):
        if i[0] == 'top':
            other = ins[1 - j]
            if kind == 'xor': return ('pass', other)
            # AND-type: output rare value r at the single pair (x0,y0); literal value at Q_cc is cc XOR polarity -> compare via gate eval:
            # absorbing iff output on Q_cc is constant for both values of the other input; test by truth table of op
            lit_val = F.val(a if j == 0 else b, cc)
            outs = set()
            for o in (0, 1):
                pa, pb = (lit_val, o) if j == 0 else (o, lit_val)
                outs.add(op[2 * pa + pb])
            return ('abs',) if len(outs) == 1 else ('pass', other)
    return None

def terminal(F, u, cc, seen=None):
    seen = seen or set()
    if u in F.Xc: return 'X'
    if u not in F.Rc: return 'new'
    if u in seen: return 'loop'
    seen.add(u)
    ri = reader_info(F, u, cc)
    if ri[0] == 'abs': return 'abs'
    o = ri[1]
    if o[0] == 'cls': return terminal(F, o[1], cc, seen)
    return 'lit'

def run(path):
    c = load(path)
    if c is None or c['V'] > 17: return
    F = Fam(c); n = F.n
    if len(F.thr) < n: return
    rows = []
    for k in sorted(F.thr):
        ci = F.thr[k]; kind, op, a, b = F.kind(ci)
        ins = [F.inkind(a), F.inkind(b)]
        if any(i[0] == 'top' for i in ins) and kind == 'and': rows.append((k, 'reader-and')); continue
        if kind != 'and': rows.append((k, kind + ('-reader' if any(i[0] == 'top' for i in ins) else ''))); continue
        rare = 1 if sum(op) == 1 else 0
        cs = [cc for cc in (0, 1) if F.val(F.first[ci], cc) == rare]
        desc = []
        for cc in cs:
            for i in ins:
                if i[0] == 'cls': desc.append(f'c{cc}:{terminal(F, i[1], cc)}')
                else: desc.append(f'c{cc}:{i[0]}')
        rows.append((k, ' '.join(desc)))
    print(c['name'], 'n=%d' % n)
    for k, d in rows: print('   thr_%d: %s' % (k, d))

if __name__ == '__main__':
    for f in sys.argv[1:]: run(f)
