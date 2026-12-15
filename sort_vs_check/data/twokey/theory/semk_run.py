import sys, time, json
from semk_lib import *
def run(name, c, exact_tmax=0, restarts=20):
    F = Fam(c); ok = kf.sort_ok(c, F.cols) if 'outputs' in c else None
    rows = []
    for cc in (0, 1):
        t = time.time(); I = Img(F, cc)
        D = F.D(I.fixed); assert len(D) == I.kill, (len(D), I.kill)
        k = len(D); RX = len(F.R | F.X)
        cone, _ = I.cone(restarts)
        ex = None
        if exact_tmax:
            ex = I.exact(exact_tmax)
        rows.append((cc, k, cone, ex))
    s = f"{name}: n={F.n} w={F.w} sort_ok={ok} gates={len(c['gates'])} N={F.N} |RuX|={len(F.R|F.X)}"
    for cc, k, cone, ex in rows:
        s += f" | c={cc} kill={k} cone={cone} kill'>={F.N-cone}" + (f" exactM={ex[0]}{'' if ex[1] else '?'}" if ex else "")
    print(s, flush=True)
    return F, rows
if __name__ == '__main__':
    base = os.path.join(HERE, '..', '..')
    et = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    for p in sys.argv[1].split(','):
        c = load_bz(p) if 'blockzero' in p or 'bzfam' in p else load(p)
        run(os.path.basename(p), c, et)
