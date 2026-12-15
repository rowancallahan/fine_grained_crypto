"""H4: explicit 3-key, w=2 B2 sorter family meeting ALL hypotheses of IsolatedMaskImpossible
(Cell33ThinMask.lean), i.e. a counterexample to IsolatedMaskImpossible.  Output: H4_iso.json (thinmask format).

Variables: key0 = (v0=top0, v1=i), key1 = (v2=x, v3=a), key2 = (v4=y, v5=b).  i = 0 (top0 fixed), t = x, t' = y.

Layers (each output = Gen0out OR (NOT top0 AND O_S2)):
  Gen0  : comparator sorter on masked inputs v AND top0 (all its gates are constant at top0 := 0  -> kill >= 3).
  S2 level (top0-free), each S2 output = O1m OR (NOT x AND O0):
    Gen1 : the x = 1 outputs computed from x-masked inputs X* = x AND *, never forming x AND NOT y
           (so the only (x,y)-only classes are x AND y, x OR y).
    Spec : the x = 0 outputs over (y,i,a,b) through ONE reader c = y OR b:
             maxl0 = b OR (NOT c AND (i OR a)),  midl0 = (i AND a) OR (c AND (i OR a)),  minl0 = c AND i AND a.
           Under y := 0 only c collapses (to the atom b); the images o&~b, OR3, o&b, MAJ, AND3 are new and distinct.
  --xor: Spec replaced by a 14-gate S3 family (H4_s3xor.py seed 12) whose only collapsing class is g' = y XOR P.
  g = x AND a: not Sym2(x,y); g|x:=0 = 0, g|x:=1 = a (trivial), so H_g holds; KSet = {g, x&y, x|y}.
  S2|x:=0 = Spec + trivial: Masked y false via g' = y OR b (h = b, g'|y:=0 = b non-constant; Thru since every
  y-dependent class is a function of c and y-free wires); not TwoKill (one collapse)."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
AND, OR, ANDN, XNOR, NOTAANDB = (0, 0, 0, 1), (0, 1, 1, 1), (0, 0, 1, 0), (1, 0, 0, 1), (0, 1, 0, 0)
gates = []
def g(o, a, b): gates.append((o, a, b)); return 6 + len(gates) - 1
T0, I, X, A, Y, B = range(6)
# ---------------- Gen0: sorter of keys when top0 = 1, on inputs masked by top0
m = [T0] + [g(AND, v, T0) for v in range(1, 6)]
def mux(s, p, q):  # s ? q : p
    return g(OR, g(ANDN, p, s), g(AND, s, q))
def cmpex(k1, k2):
    (h1, l1), (h2, l2) = k1, k2
    a_ = g(ANDN, h1, h2); e = g(XNOR, h1, h2); b_ = g(ANDN, l1, l2); c_ = g(AND, e, b_); sw = g(OR, a_, c_)
    return (mux(sw, h1, h2), mux(sw, l1, l2)), (mux(sw, h2, h1), mux(sw, l2, l1))
K = [(m[0], m[1]), (m[2], m[3]), (m[4], m[5])]
K[1], K[2] = cmpex(K[1], K[2]); K[0], K[1] = cmpex(K[0], K[1]); K[1], K[2] = cmpex(K[1], K[2])
gen0 = [K[0][0], K[0][1], K[1][0], K[1][1], K[2][0], K[2][1]]
# ---------------- S2 level, Gen1 (x = 1: keys (0,i),(1,a),(y,b)), masked by x
Xy, Xi, Xa, Xb = g(AND, X, Y), g(AND, X, I), g(AND, X, A), g(AND, X, B)
maxl1 = g(OR, Xa, g(AND, Xy, Xb))                                   # a | (y & b)
midl1 = g(OR, g(AND, g(AND, Xy, Xa), Xb), g(ANDN, g(OR, Xi, Xb), Xy))  # y ? a&b : i|b
minl1 = g(AND, Xi, g(OR, Xy, Xb))                                   # i & (y | b)
# ---------------- Spec (x = 0: keys (0,i),(0,a),(y,b))
XORSPEC = [((0,1,1,1),2,1),((0,1,0,1),0,4),((0,1,1,0),0,3),((0,0,1,1),6,2),((1,0,0,1),4,3),((1,0,1,0),7,8),((1,1,1,0),1,2),
           ((0,1,1,1),8,6),((0,1,1,1),8,9),((1,0,1,0),2,11),((1,1,1,0),4,11),((0,0,1,0),11,10),((1,1,1,0),10,14),((1,0,0,1),14,9)]
if '--xor' in sys.argv:   # XOR-type spec found by H4_s3xor.py (seed 12, n 14); vars 0..3 = y,i,a,b
    sys.path.insert(0, HERE); import H4_s3xor_eval as E
    vals = E.evalc(XORSPEC); w = [Y, I, A, B]
    for o_, a_, b_ in XORSPEC: w.append(g(o_, w[a_], w[b_]))
    maxl0, midl0, minl0 = (w[vals.index(t)] for t in (E.TG[2], E.TG[1], E.TG[0]))
else:                     # AND-type spec: single reader c = y OR b
    c = g(OR, Y, B); o = g(OR, I, A); n = g(AND, I, A)
    maxl0 = g(OR, B, g(ANDN, o, c))
    midl0 = g(OR, n, g(AND, c, o))
    minl0 = g(AND, c, n)
def s2mux(o1, o0): return g(OR, o1, g(NOTAANDB, X, o0))           # o1 already x-masked
s2 = {'maxt': g(OR, X, Y), 'midt': Xy, 'maxl': s2mux(maxl1, maxl0), 'midl': s2mux(midl1, midl0), 'minl': s2mux(minl1, minl0)}
# ---------------- full outputs
def full(gen, o2): return g(OR, gen, g(NOTAANDB, T0, o2))
outs = [gen0[0], full(gen0[1], s2['minl']), full(gen0[2], s2['midt']), full(gen0[3], s2['midl']),
        full(gen0[4], s2['maxt']), full(gen0[5], s2['maxl'])]
fam = {'n': 3, 'w': 2, 'gates': [[list(o), a, b] for o, a, b in gates], 'outputs': outs,
       'note': 'H4 counterexample to IsolatedMaskImpossible: i=0 (top0), t=x=top1 (var 2), t\'=y=top2 (var 4), g = top1 AND low1'}
path = os.path.join(HERE, 'H4_iso_xor.json' if '--xor' in sys.argv else 'H4_iso.json'); json.dump(fam, open(path, 'w'))
print('gates', len(gates), 'written', path)
