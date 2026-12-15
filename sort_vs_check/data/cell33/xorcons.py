"""XORCONS: gate-level analysis of tight masked instances (loss exactly 1 at t':=0) with XOR-type single mask gate g = t' xor/xnor h.
usage: python3 xorcons.py [--pad]    (runs on example families; prints report)"""
import sys, json, os, copy, tempfile
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h3check_impl2 import Fam, masked
XOR = ((0,1,1,0), (1,0,0,1))
OPN = {(0,1,1,0): 'xor', (1,0,0,1): 'xnor', (0,0,0,1): 'and', (0,1,1,1): 'or', (0,0,1,0): 'a&~b', (0,1,0,0): '~a&b',
       (1,0,0,0): 'nor', (1,1,1,0): 'nand', (1,0,1,1): 'a|~b', (1,1,0,1): '~a|b'}
def opn(o): return OPN.get(tuple(o), str(tuple(o)))

def load(c):
    p = tempfile.NamedTemporaryFile('w', suffix='.json', delete=False); json.dump(c, p); p.close()
    F = Fam(p.name); os.unlink(p.name); return F

def wname(F, w):
    return 'const0' if w == -1 else (f'x{w}(key{w//F.w}.bit{w%F.w})' if w < F.V else f'g{w-F.V}')

def analyse(F, tag, verbose=True, with_masked=True):
    n, w, V = F.n, F.w, F.V
    out = []
    for i in range(n):
        others = [x for x in range(n) if x != i]
        for (a, b) in ((others[0], others[1]), (others[1], others[0])):
            ti, t, tp = i*w, a*w, b*w
            R = [F.upd(F.upd(f, ti, 0), t, 0) for f in F.tabs]       # gate-by-gate restricted circuit
            Rx = {v: (F.c0 if v in (ti, t) else F.X[v]) for v in range(V)}
            def rt(wid):
                return F.c0 if wid == -1 else (Rx[wid] if wid < V else R[wid-V])
            S3 = F.image(F.image(F.tabs, ti, 0), t, 0)
            nS3 = F.N(S3); nS4 = F.N(F.image(S3, tp, 0)); loss = nS3 - nS4
            if loss != 1: continue
            M = masked(F, S3, tp, 0) if with_masked else None
            keyR = [F.nk(r) for r in R]; after = [F.upd(r, tp, 0) for r in R]
            keyA = [F.nk(r) for r in after]
            nt = [not F.Triv(r) for r in R]
            # classes -> after key
            cls_after = {}
            for k in range(len(R)):
                if nt[k]: cls_after.setdefault(keyR[k], set()).add(keyA[k] if not F.Triv(after[k]) else None)
            # reverse: after-key -> set of before-classes
            rev = {}
            for k in range(len(R)):
                if nt[k] and not F.Triv(after[k]): rev.setdefault(keyA[k], set()).add(keyR[k])
            # max block low outputs
            ob = []
            for j in range(w):
                o = F.outputs[(n-1)*w + j]
                tb = rt(o)
                ob.append(dict(bit=j, wire=wname(F, o), nontrivial=not F.Triv(tb), dep_tp=not F.indep(tb, tp),
                               after_nontrivial=not F.Triv(F.upd(tb, tp, 0))))
            masks = []
            for gk, (op, x, y) in enumerate(F.src):
                if not nt[gk] or tuple(op) not in XOR: continue
                if tp not in (x, y): continue
                partner = y if x == tp else x
                if x == tp and y == tp: continue
                ptab = rt(partner)
                if not F.indep(ptab, tp): continue
                cons = []
                for j, (op2, x2, y2) in enumerate(F.src):
                    if j <= gk or (V+gk) not in (x2, y2): continue
                    other = y2 if x2 == V+gk else x2
                    ot = rt(other)
                    d = dict(gate=j, op=opn(op2), other=wname(F, other), other_dep_tp=(other != -1 and not F.indep(ot, tp)),
                             other_trivial=bool(F.Triv(ot)), before_trivial=not nt[j], before_dep_tp=not F.indep(R[j], tp))
                    if nt[j]:
                        d['after_trivial'] = bool(F.Triv(after[j]))
                        coll = (not d['after_trivial']) and len(rev.get(keyA[j], set()) - {keyR[j]}) > 0
                        d['collides'] = bool(coll)
                        d['collides_with'] = sorted(k for k in range(len(R)) if nt[k] and keyR[k] != keyR[j] and not F.Triv(after[k]) and keyA[k] == keyA[j])[:4] if coll else []
                        d['status'] = 'trivial' if d['after_trivial'] else ('collides' if coll else 'survives')
                        d['same_class_as_earlier_consumer'] = any(keyR[c['gate']] == keyR[j] for c in cons if c.get('status'))
                    else: d['status'] = 'trivial-before'
                    cons.append(d)
                gafter_triv = bool(F.Triv(after[gk])); gcoll = (not gafter_triv) and len(rev.get(keyA[gk], set()) - {keyR[gk]}) > 0
                nts = []; seen = set()
                for c in cons:
                    if c['status'] != 'trivial-before' and keyR[c['gate']] not in seen: seen.add(keyR[c['gate']]); nts.append(c)
                masks.append(dict(g=gk, op=opn(op), partner=wname(F, partner), partner_trivial=bool(F.Triv(ptab)),
                                  g_after='trivial' if gafter_triv else ('collides(=h class)' if gcoll else 'survives'),
                                  consumers=cons, earliest2=[(c['gate'], c['status']) for c in nts[:2]],
                                  both_survive=(len(nts) >= 2 and all(c['status'] == 'survives' for c in nts[:2]))))
            readers = [(gk, opn(o), wname(F, x), wname(F, y), bool(nt[gk])) for gk, (o, x, y) in enumerate(F.src) if tp in (x, y)]
            inst = dict(readers_of_tp=readers, family=tag, i=i, t=t, tp=tp, N_S3=nS3, N_after=nS4, loss=loss, masked=M, max_block=ob, masks=masks)
            out.append(inst)
            if verbose: show(inst)
    return out

def show(I):
    print(f"\n[{I['family']}] i={I['i']} t={I['t']} t'={I['tp']}: N(S3)={I['N_S3']} N(S3|t'=0)={I['N_after']} loss={I['loss']} Masked={I['masked']}")
    print('  max block outputs:', '; '.join(f"bit{o['bit']}={o['wire']} nontriv={o['nontrivial']} dep_t'={o['dep_tp']} after_nontriv={o['after_nontrivial']}" for o in I['max_block']))
    print('  direct readers of t\' (gate, op, in1, in2, nontrivial-in-S3):', I['readers_of_tp'])
    if not I['masks']: print('  no XOR-type direct reader of t\' with t\'-independent partner (mask not a single xor gate at gate level)')
    for m in I['masks']:
        print(f"  mask g{m['g']} = {m['op']}(t', {m['partner']}) partner_trivial={m['partner_trivial']} g@t'=0: {m['g_after']}  both_earliest_survive={m['both_survive']}  earliest2={m['earliest2']}")
        for c in m['consumers'][:8]:
            print('     ', {k: v for k, v in c.items() if k not in ('collides_with',)}, c.get('collides_with') or '')

# ---- padded variants
def pad(c, kind, gk, F):
    """append gates to circuit dict c (outputs unchanged)."""
    c = copy.deepcopy(c); V = F.V; gw = V + gk; W = V + len(c['gates'])
    ex = [x for x in range(V)]
    if kind == 'extraAND':      # extra consumer of g with a fresh input partner
        for p in (1, 2, 4, 5):
            c['gates'].append([[0,0,0,1], gw, p % V])
    elif kind == 'extraXOR':
        for p in (1, 2, 4, 5):
            c['gates'].append([[0,1,1,0], gw, p % V])
    elif kind == 'dupCons':     # duplicate each existing consumer of g with a different partner
        for j, (op2, x2, y2) in enumerate(F.src):
            if gw in (x2, y2):
                other = y2 if x2 == gw else x2
                alt = (other + 1) % V
                new = [op2, gw, alt] if x2 == gw else [op2, alt, gw]
                c['gates'].append(new)
    return c

if __name__ == '__main__':
    base = os.path.dirname(os.path.abspath(__file__))
    fams = ['isolated_example_xor', 'isolated_example_and', 'h4_iso', 'h4_iso_xor', 'machine_sort_3_2', 'machine_sort_3_3',
            'hls_3_2_all_s22', 'hls_3_3_all_s25', 'hls_3_3_all_s26', 'hls_3_3_all_s27', 'h3_lift_3_3_1_i0']
    summary = []
    for f in fams:
        c = json.load(open(f'{base}/{f}.json')); F = load(c)
        print(f'\n=== {f}: n={F.n} w={F.w} gates={len(F.tabs)} SL={F.check_SL()[0]} sort={F.check_sort()}')
        res = analyse(F, f, with_masked=len(F.tabs) < 300)
        summary.append((f, 'base', len(res), sum(1 for r in res for m in r['masks'] if m['both_survive']), sum(len(r['masks']) for r in res)))
        if '--pad' in sys.argv and len(F.tabs) < 300:
            seen = set()
            for r in res:
                for m in r['masks']:
                    for kind in ('extraAND', 'extraXOR', 'dupCons'):
                        if (m['g'], kind) in seen: continue
                        seen.add((m['g'], kind))
                        c2 = pad(c, kind, m['g'], F); F2 = load(c2)
                        ok = F2.check_SL()[0] and F2.check_sort()
                        print(f'\n--- padded {f} kind={kind} at g{m["g"]}: gates={len(F2.tabs)} SL+sort ok={ok}')
                        r2 = analyse(F2, f'{f}+{kind}@g{m["g"]}', with_masked=True)
                        summary.append((f'{f}+{kind}@g{m["g"]}', 'pad', len(r2), sum(1 for q in r2 for mm in q['masks'] if mm['both_survive']), sum(len(q['masks']) for q in r2)))
    print('\n=== SUMMARY (name, kind, #loss1 instances, #masks with both earliest consumers surviving, #xor masks)')
    for s in summary: print(s)
