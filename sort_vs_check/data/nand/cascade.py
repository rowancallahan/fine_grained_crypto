#!/usr/bin/env python3
"""Cascade analysis: classify NAND-sorter members under column := pattern restriction.
usage: cascade.py [--all] files...   (loads width/*.txt, results.jsonl, keystep_adv/*.json by default)"""
import sys, os, json, glob, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'width'))
from nw import tts, verify

def load_txt(f):
    L = open(f).read().split('\n'); n, w, g, no = map(int, L[0].split())
    outs = list(map(int, L[1].split())); gates = [tuple(map(int, L[2+i].split())) for i in range(g)]
    return n, w, gates, outs

def all_circuits(base):
    out = []
    for f in sorted(glob.glob(base+'/width/init/*.txt')+glob.glob(base+'/width/out/*.txt')):
        try: n, w, g, o = load_txt(f)
        except Exception: continue
        out.append((os.path.relpath(f, base), n, w, g, o))
    for ln, l in enumerate(open(base+'/results.jsonl')):
        d = json.loads(l)
        if d['kind'] != 'sort': continue
        for k, c in enumerate(d['circuits']):
            out.append(('results.jsonl:%d:%d' % (ln, k), d['n'], d['w'], [tuple(x) for x in c['gates']], c['outputs']))
    for f in sorted(glob.glob(base+'/keystep_adv/*.json')):
        try: d = json.loads(open(f).readline())
        except Exception: continue
        if 'gate_list' in d: out.append((os.path.relpath(f, base), d['n'], d['w'], [tuple(x) for x in d['gate_list']], d['outputs']))
    for f in sorted(glob.glob(base+'/optimal/*.json')):
        d = json.loads(open(f).readline())
        out.append((os.path.relpath(f, base), d['n'], d['w'], [tuple(x) for x in d['gates']], d['outputs']))
    return out

def analyse(n, w, gates, outs, pat, col=0):
    """restriction: column `col` (bit col of every key; col=0 is the MSB) := pat (len n)."""
    N = n*w; ins, full = tts(N)
    colpos = [i*w+col for i in range(n)]; colmask_set = set(colpos)
    def evalc(ov):
        v = list(ins)
        for p, c in ov.items(): v[p] = full if c else 0
        for a, b in gates: v.append(full ^ (v[a] & v[b]))
        return v
    v0 = evalc({}); v1 = evalc({p: pat[i] for i, p in enumerate(colpos)})
    # support
    T = 1 << N
    z = [0]*N
    for p in range(N):
        m = 0
        for x in range(T):
            if not (x >> p) & 1: m |= 1 << x
        z[p] = m
    def support(f):
        return frozenset(p for p in range(N) if ((f >> (1 << p)) ^ f) & z[p])
    atoms0 = {0, full} | set(ins)
    atoms1 = {0, full} | {ins[p] for p in range(N) if p not in colmask_set}
    neg1 = {full ^ ins[p]: p for p in range(N) if p not in colmask_set}
    # distinct non-atom members (by function) with representative gate
    mem = {}
    for gi in range(len(gates)):
        f = v0[N+gi]
        if f not in atoms0 and f not in mem: mem[f] = gi
    M0 = len(mem)
    cls = {'col_only': 0, 'neg_lit': 0, 'pos_lit_noncol': 0, 'const_other': 0, 'survive': 0}
    cls_dead_col = 0; imgs = {}
    for f, gi in mem.items():
        g = v1[N+gi]; S = support(f)
        if S <= colmask_set:
            cls['col_only'] += 1; assert g in (0, full)
        elif g in (0, full): cls['const_other'] += 1
        elif g in atoms1: cls['pos_lit_noncol'] += 1
        elif g in neg1: cls['neg_lit'] += 1
        else: cls['survive'] += 1
        if g not in atoms1: imgs.setdefault(g, 0); imgs[g] += 1
    M1 = len(imgs)
    merges = sum(c-1 for c in imgs.values())
    # outputs that are column-only
    return dict(M0=M0, M1=M1, drop=M0-M1, merges=merges, **cls)

def colonly_total(n, w, gates, outs):
    r = analyse(n, w, gates, outs, (0,)*n)
    return r

if __name__ == '__main__':
    base = os.path.dirname(os.path.abspath(__file__))
    cs = all_circuits(base)
    seen = set(); rows = []
    for name, n, w, g, o in cs:
        N = n*w
        if N > 12 or n < 2 or (n, w) == (2, 1): continue
        key = (n, w, tuple(g), tuple(o))
        if key in seen: continue
        seen.add(key)
        if not verify(n, w, g, o): continue
        r = analyse(n, w, g, o, (0,)*n)
        r1 = analyse(n, w, g, o, (1,)*n)
        print('%-52s n=%d w=%d gates=%3d M=%3d | col0: colonly=%2d neg=%2d pos=%2d constother=%2d merges=%2d drop=%2d | col1: colonly=%2d neg=%2d drop=%2d | 5(n-1)+1=%d' % (
            name[-52:], n, w, len(g), r['M0'], r['col_only'], r['neg_lit'], r['pos_lit_noncol'], r['const_other'], r['merges'], r['drop'],
            r1['col_only'], r1['neg_lit'], r1['drop'], 5*(n-1)+1), flush=True)
