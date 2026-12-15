"""Task 2: role classification (COMPARE chain, SHARED d_j, MOVE p_j & output xors) of dead classes in natural network sorters."""
import sys
from iso_lib import *
from collections import Counter

def roles(n, w, net=None):
    """per-gate (role, layer j, comparator index) in kf.network_sorter order"""
    R = []; net = net or kf.NETS[n]
    for ci, _ in enumerate(net):
        if w == 1: R += [('COMPARE', 0, ci)] * 2; continue
        R += [('SHARED', j, ci) for j in range(w)]
        R += [('COMPARE', w - 1, ci)]
        for j in range(w - 2, -1, -1): R += [('COMPARE', j, ci)] * 3
        R += [('MOVE', j, ci) for j in range(w)]
        R += [('MOVE', j, ci) for j in range(w)]
        R += [('MOVE', j, ci) for j in range(w)]   # placeholder fixed below
    return R

def roles2(n, w, net=None):
    R = []; net = net or kf.NETS[n]
    for ci, _ in enumerate(net):
        R += [('SHARED', j, ci) for j in range(w)]
        R += [('COMPARE', w - 1, ci)]
        for j in range(w - 2, -1, -1): R += [('COMPARE', j, ci)] * 3
        R += [('MOVE', j, ci) for j in range(w)]      # p_j
        R += [('MOVE', j, ci) for j in range(w)]      # min out
        R += [('MOVE', j, ci) for j in range(w)]      # max out
    return R

def dead_reps(F, I, cone=None):
    """reps (first occurrence per original class) that are killed: trivial image, or merged into / not in cone"""
    C = set(I.cone(3)[1]) if cone is None else cone
    dead = set(); seen = set()
    for r in F.reps:
        y = I.cls[r]
        if y is None or y not in C or y in seen: dead.add(r)
        else: seen.add(y)
    return dead

def hist(F, dead, R):
    h = Counter()
    for r in dead: h[R[r - F.V][0]] += 1
    return h

def bylayer(F, dead, R):
    h = Counter()
    for r in dead: h[R[r - F.V][1]] += 1
    return dict(sorted(h.items()))

if __name__ == '__main__':
    for n, w in [(2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)]:
        c = kf.network_sorter(n, w); F = Fam(c); R = roles2(n, w)
        assert len(R) == len(c['gates'])
        tot = Counter(R[r - F.V][0] for r in F.reps)
        print(f"== net n={n} w={w} N={F.N} gates={len(R)} reps by role {dict(tot)}")
        # Z(0,c) kill
        for cc in (0, 1):
            I = Img(F, cc)
            D = F.D(I.fixed); print(f"  Z(0,{cc}) syn kill {len(D)} roles {dict(hist(F, D, R))} layers {bylayer(F, D, R)}")
            dead = dead_reps(F, I)
            print(f"           kill' {len(dead)} roles {dict(hist(F, dead, R))} layers {bylayer(F, dead, R)}")
        # best iso
        best = None
        for k in range(n):
            for side in (0, 1):
                I = IsoImg(F, iso_fixed(n, w, k, side)); dead = dead_reps(F, I)
                if best is None or len(dead) > best[0]: best = (len(dead), k, side, dead, I)
        L, k, side, dead, I = best
        print(f"  ISO best k={k} side={side}: kill' {L} (syn {I.kill}) roles {dict(hist(F, dead, R))} layers {bylayer(F, dead, R)}")
        alive = [r for r in F.reps if r not in dead]
        print(f"     surviving by role {dict(hist(F, set(alive), R))}; comparators: ", end='')
        cc = Counter(R[r - F.V][2] for r in dead); print(dict(sorted(cc.items())), "per-comparator gates", 7 * w - 2)
