"""Order/move sharing in 3-key sorters.  usage: jobs_share.py CIRCUIT.json ...
Definitions (all on the cone of the outputs, T; rows = inputs with 3 pairwise distinct keys):
 - an INDEX SET I is a set of k gate wires whose joint value DETERMINES the sorting permutation pi
   (no value tuple occurs for two different pi; a decoder from the k bits to pi is then a function of k bits).
 - O(I) = union of cones of the wires of I   ("order part": what is needed to compute the order type in encoding I).
 - M(I) = gates reachable backward from the outputs WITHOUT entering a wire of I (I wires are cut = advice);
          this is a PLACE circuit with advice I.
 - shared(I) = |O(I) & M(I)|: gates used both by the order computation and by the move.
 |T| = |O| + |M| - shared always (every gate of T is in O or M, I is in O).
We minimise |O(I)| over index sets of size 3 (information minimum), then report |M|, shared; also the index set
minimising |O|+|M| (= |T| + shared), i.e. the cut with LEAST sharing, and the one with MOST sharing."""
import sys, itertools, collections
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from positions import load, cone


def run(path, ks):
    n, W, gates, outs = load(path); N = n*W
    rows = [xs for xs in itertools.product(range(1 << W), repeat=3) if len(set(xs)) == 3]
    perm = [tuple(sorted(range(3), key=lambda i: xs[i])) for xs in rows]
    perms = sorted(set(perm))
    V = []
    for xs in rows:
        w = [(x >> (W-1-j)) & 1 for x in xs for j in range(W)]
        for a, b, f in gates: w.append(f[2*w[a] + w[b]])
        V.append(w)
    # sanity: sorts
    for xs, w in zip(rows, V):
        o = [w[g] for g in outs]
        assert [int(''.join(map(str, o[k*W:(k+1)*W])), 2) for k in range(3)] == sorted(xs), path
    cn = cone(N, gates, outs); T = len(cn)
    # per wire, per perm: bitset of rows (within perm) where wire = 1
    idx = {p: [r for r in range(len(rows)) if perm[r] == p] for p in perms}
    A = {}; full = {}
    for p in perms:
        full[p] = (1 << len(idx[p])) - 1
        for g in cn:
            m = 0
            for t, r in enumerate(idx[p]):
                if V[r][g]: m |= 1 << t
            A[g, p] = m
    cmask = {}
    for g in sorted(cn):
        a, b, _ = gates[g-N]; mk = 1 << g
        for q in (a, b):
            if q >= N: mk |= cmask[q]
        cmask[g] = mk
    pc = lambda x: bin(x).count('1')
    def Mset(I):
        seen = 0; st = [o for o in outs if o >= N]; Is = set(I)
        while st:
            x = st.pop()
            if x < N or (seen >> x) & 1 or x in Is: continue
            seen |= 1 << x; a, b, _ = gates[x-N]; st += [a, b]
        return seen
    def valid(I):
        pres = []
        for p in perms:
            s = 0
            for t in range(1 << len(I)):
                m = full[p]
                for bit, g in enumerate(I):
                    m &= A[g, p] if (t >> bit) & 1 else (full[p] & ~A[g, p])
                    if not m: break
                if m: s |= 1 << t
            pres.append(s)
        acc = 0
        for s in pres:
            if acc & s: return False
            acc |= s
        return True
    print(f"{path.split('/')[-1]}  n=3 w={W}  |T|={T}  distinct-key rows={len(rows)}")
    for k in ks:
        res = []
        for I in itertools.combinations(cn, k):
            O = 0
            for g in I: O |= cmask[g]
            if valid(I):
                M = Mset(I); res.append((pc(O), pc(M), pc(O & M), I))
        if not res: print(f"  k={k}: no index set of {k} gate wires"); continue
        mn = min(res); lo = min(res, key=lambda t: (t[2], t[0]+t[1])); hi = max(res, key=lambda t: (t[2], -t[0]))
        print(f"  k={k}: {len(res)} index sets")
        for lab, t in (('min |O|', mn), ('least shared', lo), ('most shared', hi)):
            print(f"    {lab:12s} |O|={t[0]:3d} |M|={t[1]:3d} shared={t[2]:3d} order-only={t[0]-t[2]:3d} move-only={t[1]-t[2]:3d}  I={t[3]}")
        if len(res) and k >= 3: break
if __name__ == '__main__':
    ks = [int(a) for a in sys.argv[1].split(',')]
    for p in sys.argv[2:]: run(p, ks)
