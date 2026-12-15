"""phi_peel: Phi of the images of a sorter circuit under ALL partial layer fixings (layers L := c).  The image is an SL family containing the
(w-k)-bit sorter outputs, so its Phi is an upper bound for Phi_min(n, w-k) (the min over families), and shows that the circuit values (5n-6)w-1 are NOT the family minima.
usage: python3 phi_peel.py name...   (names from phi_run.fams)"""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P, phi_run

def peel(c):
    n, w = c['n'], c['w']; res = {}
    base = P.phi_full(c)
    for lay in itertools.product((None, 0, 1), repeat=w):
        k = sum(x is not None for x in lay)
        if k == w: continue
        fixed = {}
        for j, x in enumerate(lay):
            if x is not None:
                for v in P.layer(c, j): fixed[v] = x
        cols, m, free = P.evaluate(c, fixed)
        outs = [c['outputs'][i * w + j] for i in range(n) for j in range(w) if lay[j] is None]
        img = P.phi_info(c, fixed, outs, cols)
        res.setdefault(w - k, []).append((img['Phi'], img['N'], lay))
    return base['Phi'], base['N'], res

if __name__ == '__main__':
    fl = dict(phi_run.fams(15))
    for name in sys.argv[1:]:
        d = fl[name]; c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
        phi, N, res = peel(c)
        print(f'{name}: n={c["n"]} w={c["w"]} N={N} Phi={phi}; images by remaining width w\': min/max Phi, (N of argmin), formula (5n-6)w\'-1')
        for wp in sorted(res, reverse=True):
            r = res[wp]; mn = min(r, key=lambda t: t[:2]); mx = max(r, key=lambda t: t[:2])
            print(f'   w\'={wp}: min Phi {mn[0]} (N={mn[1]}, fix={mn[2]})  max {mx[0]}   formula {(5*c["n"]-6)*wp-1}')
