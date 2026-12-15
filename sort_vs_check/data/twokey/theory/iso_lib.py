"""iso: isolation fixing.  Top bits: key k -> 0 (min isolated) / others -> 1, or mirror.  Optionally key k's low bits := const.
kill' = N - cone(image classes needed for residual outputs).  Reuses semk_lib.Img machinery with a general `fixed`."""
import sys, os, json, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from semk_lib import *

class IsoImg(Img):
    def __init__(s, F, fixed):
        s.F = F; s.j = 0; s.fixed = dict(fixed)
        sel = kf.restrict_mask(F.n, F.w, fixed); s.sel = sel
        m = int(sel.sum())
        free = [F.cols[v][sel] for v in range(F.V) if v not in fixed]
        tr = kf.trivset(free) if free else set(); tr.add(kf.norm(np.zeros(m, dtype=np.uint8)))
        s.tr = tr; ids = {}; s.cls = {}
        for wi in range(len(F.cols)):
            k = kf.norm(F.cols[wi][sel])
            s.cls[wi] = None if k in tr else ids.setdefault(k, len(ids))
        s.ncls = len(ids)
        s.opts = {y: set() for y in range(s.ncls)}
        for g, (op, a, b) in F.gate.items():
            y = s.cls[g]
            if y is None: continue
            ins = frozenset(x for x in (s.cls.get(a) if a >= 0 else None, s.cls.get(b) if b >= 0 else None) if x is not None)
            if y in ins: continue
            s.opts[y].add(ins)
        s.outs = sorted({s.cls[o] for o in F.c['outputs']} - {None})
        s.kill = F.N - s.ncls
        s.derivable = s.lfp(set(range(s.ncls)))

def iso_fixed(n, w, k, side, low=None):
    """side 0: key k top=0, others 1 (min isolated); side 1: key k top=1, others 0. low: None or const for key k's low bits."""
    f = {i * w: (1 - side if i != k else side) if False else (side ^ 1 if i != k else side) for i in range(n)}
    # side0: k->0, others->1 ; side1: k->1, others->0
    f = {i * w: (side if i == k else 1 - side) for i in range(n)}
    if low is not None:
        for j in range(1, w): f[k * w + j] = low
    return f

def best_iso(F, restarts=3, lows=(None, 0, 1), keys=None, sides=(0, 1)):
    """returns (best kill', best syntactic kill, argmax descr)"""
    bestk = (-1, None); bests = (-1, None); allr = []
    for k in (range(F.n) if keys is None else keys):
        for side in sides:
            for low in lows:
                I = IsoImg(F, iso_fixed(F.n, F.w, k, side, low))
                cone, _ = I.cone(restarts)
                kp = F.N - cone; ks = I.kill
                allr.append((k, side, low, ks, kp))
                if kp > bestk[0]: bestk = (kp, (k, side, low))
                if ks > bests[0]: bests = (ks, (k, side, low))
    return bestk, bests, allr

def getfam(path):
    c = load_bz(path) if ('blockzero' in path or 'bzfam' in path) else load(path)
    return c
