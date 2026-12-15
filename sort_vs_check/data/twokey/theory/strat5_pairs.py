r"""Per family and c: |D|=kill(Z(0,c)), |R u X|, E = D \ (R u X); per pair P: D1=kills of 'others:=c', D2=D\D1, F_P = E \ D1.
Hitting set number of {F_P} = what the pair reduction alone can certify for |E|."""
import sys, itertools
from strat5_lib import *

def min_hit(sets, limit=2000000):
    sets = [frozenset(s) for s in sets]
    if any(not s for s in sets): return None
    best = [len(sets)]
    def rec(rem, k):
        if not rem: best[0] = min(best[0], k); return
        if k + 1 >= best[0]: return
        # branch on smallest set
        s = min(rem, key=len)
        for e in s:
            rec([t for t in rem if e not in t], k + 1)
    rec(list(set(sets)), 0)
    return best[0]

if __name__ == '__main__':
    only = sys.argv[1:]
    print('family n w N | c |D| |RuX| |E| | pairs: min|D2| min|F_P| |UF_P| hit(F_P)')
    for name, c in families():
        if only and not any(o in name for o in only): continue
        F = Fam(c)
        if not kf.sort_ok(c, F.cols): print(name, 'NOT SORTER'); continue
        for cc in (0, 1):
            D = F.D(F.Z(cc)); RX = F.R | F.X; E = D - RX
            Fs = []; d2 = []
            for P in itertools.combinations(range(F.n), 2):
                oth = [i for i in range(F.n) if i not in P]
                D1 = F.D(F.Z(cc, oth)); assert D1 <= D
                d2.append(len(D - D1)); Fs.append(E - D1)
            U = set().union(*Fs)
            print(f'{name} {F.n} {F.w} {F.N} | c={cc} {len(D)} {len(RX)} {len(E)} | {min(d2)} {min(len(f) for f in Fs)} {len(U)} {min_hit(Fs)}', flush=True)
