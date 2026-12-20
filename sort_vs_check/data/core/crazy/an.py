from lib import *
from collections import Counter

def restrict_fam(fam, n, fix):
    """restrict functions to subcube fix (dict var->val); return list of (orig tt, new tt on n-len(fix) vars) """
    keep = [i for i in range(n) if i not in fix]
    m = len(keep); out = []
    rows = []
    for r in range(1 << m):
        full = 0
        for j, i in enumerate(keep):
            if (r >> j) & 1: full |= 1 << i
        for i, v in fix.items():
            if v: full |= 1 << i
        rows.append(full)
    res = []
    for t in fam:
        x = 0
        for r, fr in enumerate(rows):
            if (t >> fr) & 1: x |= 1 << r
        res.append(x)
    return res, m

def norm(x, m):
    full = (1 << (1 << m)) - 1
    return (~x & full) if x & 1 else x

def swapkeys_tt(x, m, perm):
    """perm: list new var index for each old var (permutation of inputs)"""
    y = 0
    for r in range(1 << m):
        if (x >> r) & 1:
            r2 = 0
            for i in range(m):
                if (r >> i) & 1: r2 |= 1 << perm[i]
            y |= 1 << r2
    return y

def residual_family(fam, n, fix, swap=False, nkeys=2):
    """class family (set of normalized nontrivial tts) on remaining vars"""
    res, m = restrict_fam(fam, n, fix)
    iv = set(invars(m)); out = set()
    for x in res:
        if swap:
            perm = [(i // nkeys) * nkeys + (nkeys - 1 - i % nkeys) for i in range(m)]
            x = swapkeys_tt(x, m, perm)
        x = norm(x, m)
        if x == 0 or x in iv: continue
        out.add(x)
    return frozenset(out), m

def le_restrictions(w):
    """list of (name, fix, swap) giving LE_{w-1} (up to key swap)"""
    R = []
    for l in range(w):
        for c in (0, 1):
            R.append(('tie%d_%d%d' % (l, c, c), {2 * l: c, 2 * l + 1: c}, False))
    l = w - 1
    R.append(('bot01', {2 * l: 0, 2 * l + 1: 1}, False))
    R.append(('bot10', {2 * l: 1, 2 * l + 1: 0}, True))
    return R

def support(x, m):
    s = []
    for i in range(m):
        d = 0
        for r in range(1 << m):
            if not (r >> i) & 1:
                if ((x >> r) & 1) != ((x >> (r | (1 << i))) & 1): d = 1; break
        if d: s.append(i)
    return s

def anf(x, m):
    """mobius transform; returns int bitmask of monomials"""
    a = [(x >> r) & 1 for r in range(1 << m)]
    for i in range(m):
        for r in range(1 << m):
            if (r >> i) & 1: a[r] ^= a[r ^ (1 << i)]
    return a

def deg(x, m):
    a = anf(x, m)
    return max([bin(r).count('1') for r in range(1 << m) if a[r]] + [0])
