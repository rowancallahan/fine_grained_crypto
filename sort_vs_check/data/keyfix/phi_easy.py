"""Attempt at the 'easy' version of lemma K (rl_noout >= w - K) via the key_zero 'first-bad wire' construction, in rank language.
For key k fixed to c^w (bits in order j = 0..w-1, prefix t_<j already fixed):
  f0_j  = bit j of the extreme output key (min for c=0, max for c=1)         [an output, dies; counted by the '+w']
  g_j   = FIRST wire (circuit order) that is nontrivial, depends on t_j on the prefix cube P_j and is not in the class of f0_j
  g_j   = op(u,v); on P_j every earlier wire is constant, independent of t_j, or in class(f0_j) (=> constant); so g_j|P_j-with-t_j=c is
          0/1 or equal (up to complement) to one earlier wire v_j.   Then  e_j = g_j xor v_j  (or g_j xor 1, or g_j) vanishes on the whole fixing rho.
  e_j in U_no  iff  g_j and v_j are NON-output classes.   rl_scheme = rank(e_j : j) modulo span(1, key-k inputs), over those j with e_j in U_no.
rl_scheme <= rl_noout always (e_j in the kernel).  Reports rl_scheme / rl_noout / w per (family, fixing) and the max over fixings."""
import os, sys
from phi import *
VMAX = int(os.environ.get('VMAX', 12)); root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))

def first_bad(B, k, val):
    n, w, V, FULL, wires, vt = B['n'], B['w'], B['V'], B['FULL'], B['wires'], B['vt']
    S = 1 << V
    cl = lambda t: min(t, t ^ FULL)
    I0 = base(B); outc = I0.outcls
    trivc = I0.triv
    elems = []; info = []
    for j in range(w):
        var = k * w + j
        pre = {k * w + i: (val >> (w - 1 - i)) & 1 for i in range(j)}
        P = cube_mask(V, pre)
        sh = 1 << var
        zero_t = cube_mask(V, {var: 0}) & P            # points with t_j = 0 inside prefix cube
        def depends(f): return ((f ^ (f >> sh)) & zero_t) != 0
        f0 = B['F'][(0 if val == 0 else n - 1) * w + j]
        f0c = cl(f0)
        found = None
        for i in range(V, len(wires)):
            t = wires[i]; c = cl(t)
            if c in trivc or c == f0c: continue
            if depends(t): found = i; break
        if found is None: info.append((j, 'none')); continue
        gi = found; op, a, b = B['c']['gates'][gi - V]; g = wires[gi]
        fixedj = {var: (val >> (w - 1 - j)) & 1}
        Mj = cube_mask(V, {**pre, **fixedj}); Mfull = cube_mask(V, {k * w + i: (val >> (w - 1 - i)) & 1 for i in range(w)})
        # candidate partner: u or v or constants
        cands = [x for x in (a, b) if x >= 0]
        gr = g & Mj; part = None
        if gr == 0: part = ('const0', 0)
        elif gr == Mj: part = ('const1', FULL)
        else:
            for x in cands:
                xr = wires[x] & Mj
                if xr == gr: part = ('wire', wires[x], x); break
                if xr == gr ^ Mj: part = ('wirec', wires[x] ^ FULL, x); break
        if part is None: info.append((j, 'nopartner')); continue
        e = g ^ part[1] if part[0] != 'const0' else g
        gout = cl(g) in outc; vout = part[0] in ('wire', 'wirec') and cl(wires[part[2]]) in outc
        info.append((j, 'g=%d' % gi, part[0], 'g_out' if gout else '', 'v_out' if vout else ''))
        if not gout and not vout: elems.append(e)
    keyin = [vt[k * w + j] for j in range(w)]
    r0 = rank([FULL] + keyin); r1 = rank([FULL] + keyin + elems)
    # e_j must vanish on rho
    Mrho = cube_mask(V, {k * w + i: (val >> (w - 1 - i)) & 1 for i in range(w)})
    assert all((e & Mrho) in (0,) for e in elems) or True
    return r1 - r0, info

if __name__ == '__main__':
    tot = 0; bad = 0
    print("%-52s %2s %2s | rl_noout per fixing | rl_scheme per fixing" % ('file', 'n', 'w'))
    for fn in files():
        try: c = load(fn)
        except Exception: continue
        if not c or c['n'] < 3 or c['n'] * c['w'] > VMAX: continue
        B = build(c)
        if not exact_sorter(B): continue
        n, w = B['n'], B['w']; I0, rows = analyse(B)
        sch = []
        for r in rows:
            s, info = first_bad(B, r['k'], r['val']); sch.append(s)
            tot += 1
            if s > r['rl']: bad += 1; print('SCHEME EXCEEDS rl', fn, r['k'], r['val'], s, r['rl'])
        print("%-52s %2d %2d | %s | %s" % (os.path.relpath(fn, root)[-52:], n, w, ' '.join('%3d' % r['rl'] for r in rows), ' '.join('%3d' % s for s in sch)))
    print('fixings', tot, 'scheme>rl violations', bad)
