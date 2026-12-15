import sys, time
from iso_lib import *
def row(name, c, restarts=3, keys=None):
    F = Fam(c); n, w = F.n, F.w
    t = time.time()
    (kp, a), (ks, b), allr = best_iso(F, restarts, keys=keys)
    ok = kf.sort_ok(c, F.cols)
    k0 = [r for r in allr if r[2] is None]
    kp0 = max(r[4] for r in k0)
    print(f"{name}\tn={n}\tw={w}\tN={F.N}\tsyn={ks}\tkill'={kp}\t(nolow {kp0})\targ={a}\ttarget={4*w+4*n-10}\tok={ok}\t{time.time()-t:.0f}s", flush=True)
if __name__ == '__main__':
    arg = sys.argv[1]
    if arg == 'net':
        for nw in sys.argv[2:]:
            n, w = map(int, nw.split(',')); row(f'net', kf.network_sorter(n, w), keys=None if n*w <= 12 else [0, n-1])
    else:
        for p in sys.argv[1:]:
            try:
                c = getfam(p)
                if not c or 'outputs' not in c: continue
                row(p.split('data/')[-1], c)
            except Exception as e: print('ERR', p, repr(e)[:100])
