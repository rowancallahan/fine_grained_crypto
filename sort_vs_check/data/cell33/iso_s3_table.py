"""iso_s3_table.py -- prints the S3 class table (class, image under t':=0, fiber structure) of the isolated examples, taken from the full
6-variable sorter family (not from the 4-variable design), and checks criterion C of ISOMASK_PAPER.md section 2.4."""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import iso_build as B
from iso import *
C = B.C
Y = C.X[4]; P = C.X[1]; Q = C.X[3]; R = C.X[5]; one = C.full
def f_(fn):
    r = 0
    for k in range(64):
        y, p, q, r_ = (k >> 1) & 1, (k >> 4) & 1, (k >> 2) & 1, k & 1
        if fn(y, p, q, r_): r |= 1 << k
    return r
named = {
 'p|q (h)': f_(lambda y,p,q,r: p|q), 'p&q (m)': f_(lambda y,p,q,r: p&q), 'p|~q (u1)': f_(lambda y,p,q,r: p|(1-q)),
 '~r&(p|~q) (z3)': f_(lambda y,p,q,r: (1-r)&(p|(1-q))), '~(r|pq) (z)': f_(lambda y,p,q,r: 1-(r|(p&q))), '(p|q)^r (z2)': f_(lambda y,p,q,r: (p|q)^r),
 'y^(p|q) (G)': f_(lambda y,p,q,r: y^(p|q)), '(p|q)&~y (G)': f_(lambda y,p,q,r: (p|q)&(1-y)),
 'p&~r': f_(lambda y,p,q,r: p&(1-r)), 'p&q&r': f_(lambda y,p,q,r: p&q&r), '(p^q)&~r': f_(lambda y,p,q,r: (p^q)&(1-r)), 'maj(p,q,r)': f_(lambda y,p,q,r: int(p+q+r>=2)),
 '(p|q)&~r': f_(lambda y,p,q,r: (p|q)&(1-r)), 'p|q|r': f_(lambda y,p,q,r: p|q|r),
 'O_min=pq&(y|r)': f_(lambda y,p,q,r: p&q&(y|r)), 'O_mid': f_(lambda y,p,q,r: (p|q) if y else int(p+q+r>=2)), 'O_max': f_(lambda y,p,q,r: r if y else (p|q|r)),
}
nm = {C.nm(v): k for k, v in named.items()}
def name(f): return nm.get(C.nm(f), '?%x' % C.nm(f))
for variant in ('xor', 'and'):
    F, Out = B.build(variant=variant); S = F.set
    S3 = image(C, image(C, S, [(0, 0)]), [(2, 0)])
    cls = {}
    for f in S3:
        if not C.isTriv(f): cls.setdefault(C.nm(f), f)
    print('###', variant, 'classes', len(cls))
    fib = {}
    for k, f in cls.items():
        im = C.restrict(f, 4, 0); key = None if C.isTriv(im) else C.nm(im)
        fib.setdefault(key, []).append(k)
        print('| %-18s | %-3s | %-18s |' % (name(f) if C.nm(f) in nm else 'O?', 'dep' if C.dep(f, 4) else 'ind', 'trivial' if key is None else name(im)))
    print('trivial-image classes:', len(fib.get(None, [])), ' fibers of size>=2:', [len(v) for k, v in fib.items() if k is not None and len(v) >= 2], 'criterion C holds:',
          len(fib.get(None, [])) == 0 and [len(v) for k, v in fib.items() if len(v) >= 2] == [2])
    print('TwoKill (brute force):', twokill(C, 4, 0, S3) is not None)
