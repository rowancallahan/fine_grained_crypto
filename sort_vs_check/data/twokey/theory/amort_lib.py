"""amort: builders (generic n-key, w-bit) + per-layer tight / kill' measurement.
Layer j = bit j (0 = MSB) of all keys.  best kill at layer j = max_c ; kill' lower bound = N - cone (reverse-delete), exact optional."""
import sys, os, random, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from semk_lib import *          # Img, Fam, kf, load_bz, np ...
BASE = os.path.join(HERE, '..', '..')
SMALL = {(e['n'], e['k']): e['sort'] for e in json.load(open(os.path.join(BASE, 'small_cases.json')))}
AND = (0, 0, 0, 1); OR = (0, 1, 1, 1); XOR = (0, 1, 1, 0); ANDN = (0, 0, 1, 0)   # ANDN = a & ~b
NETS = kf.NETS

def cmp_variant(bd, A, B_, var):
    """comparator on MSB-first wire lists; var in xor|mux|prefix. returns (min, max)"""
    w = len(A)
    if var == 'xor': return kf.comparator(bd, A, B_)
    t = [bd.add(XOR, A[j], B_[j]) for j in range(w)]
    if var == 'prefix':
        gt = bd.add(ANDN, A[0], B_[0]); eq = bd.add((1, 0, 0, 1), A[0], B_[0])
        for j in range(1, w):
            d = bd.add(ANDN, A[j], B_[j]); x = bd.add(AND, eq, d); gt = bd.add(OR, gt, x)
            if j < w - 1: eq = bd.add(ANDN, eq, t[j])
        p = [bd.add(AND, gt, t[j]) for j in range(w)]
        return [bd.add(XOR, A[j], p[j]) for j in range(w)], [bd.add(XOR, B_[j], p[j]) for j in range(w)]
    # mux: ripple gt then 3-gate mux per bit
    gt = bd.add(ANDN, A[w - 1], B_[w - 1])
    for j in range(w - 2, -1, -1):
        u = bd.add(XOR, A[j], gt); v = bd.add(AND, u, t[j]); gt = bd.add(XOR, v, gt)
    mn = []; mx = []
    for j in range(w):
        mn.append(bd.add(OR, bd.add(ANDN, A[j], gt), bd.add(AND, B_[j], gt)))
        mx.append(bd.add(OR, bd.add(AND, A[j], gt), bd.add(ANDN, B_[j], gt)))
    return mn, mx

def build(n, w, var='xor', mask=None, rng=None, net=None, gadget=False):
    """mask: None | 'layer' (every layer, every key: x -> (x^h)^h, h a lower-layer var of random key)
             | 'chain' (h = next layer of the same key)  | 'gray' (h = x_{i,j+1}^x_{i,j+2}-style chain, 2-level)"""
    rng = rng or random.Random(0)
    bd = kf.B(n, w); K = [[i * w + j for j in range(w)] for i in range(n)]
    if mask:
        for j in range(w - 2, -1, -1):          # lower layers first so h can itself be masked-free literal
            for i in range(n):
                if mask == 'layer': h = rng.choice([k * w + jj for k in range(n) for jj in range(j + 1, w)])
                elif mask == 'chain': h = i * w + j + 1
                elif mask == 'gray':
                    h = bd.add(XOR, i * w + j + 1, i * w + min(j + 2, w - 1)) if j + 2 < w else i * w + j + 1
                g = bd.add(XOR, K[i][j], h); K[i][j] = bd.add(XOR, g, h)
    for a, b in (net or NETS[n]):
        K[a], K[b] = cmp_variant(bd, K[a], K[b], var)
    outs = [x for k in K for x in k]
    c = {'n': n, 'w': w, 'gates': bd.g, 'outputs': outs}
    if gadget and n == 2:       # reader gadget on top outputs: min_top = (x1|(~x2&h))&(x2|(~x1&~h)), h = lower bit of key 0
        h = 1 if w > 1 else 0
        x1, x2 = 0, w
        t1 = bd.add(ANDN, h, x2); r1 = bd.add(OR, x1, t1)         # x1 | (~x2 & h)
        nh = bd.add((1, 1, 0, 0), h, h)                              # ~h
        t2 = bd.add(ANDN, nh, x1); r2 = bd.add(OR, x2, t2)
        a = bd.add(AND, r1, r2)                                      # == x1&x2 = min top
        # replace min top output by a (extra gadget gates live only on the output)
        c['outputs'][0] = a; c['gates'] = bd.g
    return c

def best_known(n, w, fallback=None):
    e = SMALL.get((n, w))
    return (e[1], True) if e else (fallback, False)

def layer_table(c, restarts=2, exact_tmax=0, F=None):
    """per layer j: dict(j, kill=[k0,k1], RC=[..], tight=[..], kp=[lb0,lb1])"""
    F = F or Fam(c); rows = []
    for j in range(F.w):
        r = dict(j=j, kill=[], RC=[], tight=[], kp=[], exact=[])
        for cc in (0, 1):
            I = Img(F, cc, j); cone, _ = I.cone(restarts)
            kp = F.N - cone; ex = False
            if exact_tmax and kp <= 4 * F.n + 2 * F.n:      # only settle borderline cases exactly
                M, ok = I.exact(exact_tmax)
                if ok: kp = F.N - M; ex = True
            r['kill'].append(I.kill); r['RC'].append(len(I.RC)); r['tight'].append(I.kill == len(I.RC)); r['kp'].append(kp); r['exact'].append(ex)
        rows.append(r)
    return F, rows

def summarize(F, rows):
    n = F.n; thr = 4 * (n - 1)
    # best c = argmax kill (syntactic) for tight; argmax kp for weak
    tight_best = sum(1 for r in rows if r['tight'][max((0, 1), key=lambda c: r['kill'][c])])
    tight_any = sum(1 for r in rows if any(r['tight']))
    bestkp = [max(r['kp']) for r in rows]
    weak = sum(1 for b in bestkp if b <= thr)
    S = sum(bestkp)
    return dict(N=F.N, tight_best=tight_best, tight_any=tight_any, weak=weak, bestkp=bestkp, S=S, a=S / (n * F.w))
