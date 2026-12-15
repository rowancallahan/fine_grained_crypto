"""Per-family table for n=3 (wp=2,3): quantities behind the sub-lemmas of PROOF.md.  usage: python3 stats.py [files]  (writes stats.out via shell redirect)"""
import sys, os
import numpy as np
import c33

def analyse(path):
    c = c33.load(path)
    F = c33.Fam(c)
    rows = {}
    for j in range(F.wp):
        for cc in (0, 1):
            L = F.layer(j, cc)
            R, O, C, P = L['R'], L['O'], L['C'], L['P']
            rows[(j, cc)] = dict(kill=L['kill'], R=len(R), O=len(O), C=len(C), RC=len(R | C), RO=len(R | O), P=len(P), coll=L['coll'],
                                 g1=L['g1'], g1_pure=(L['g1'] in P) if L['g1'] is not None else None,
                                 g1_out=(L['g1'] in O), g1_nreads=len(F.reads[L['g1']] & F.lay(j)) if L['g1'] is not None else None,
                                 fr_distinct=len({x for x in L['fr'].values()}), fr_in_O=sum(1 for x in L['fr'].values() if x in O),
                                 pure_not_O=len(P - O))
    return F, rows

if __name__ == '__main__':
    files = sys.argv[1:] or c33.fam_files()
    print('family | S=sorter | per (j=0,c): kill R O C RC RO P g1pure(p) g1out(o) | max kill | sumR maxRO')
    glob_min = {}
    for f in files:
        try: F, rows = analyse(f)
        except Exception as e: print(f, 'ERR', e); continue
        rel = os.path.relpath(f, os.path.join(c33.HERE, '..'))
        r0, r1 = rows[(0, 0)], rows[(0, 1)]
        mx = max((v['kill'], k) for k, v in rows.items())
        Rs = [rows[(j, 0)]['R'] for j in range(F.wp)]
        ROm = max(max(rows[(j, 0)]['RO'], 0) for j in range(F.wp))
        def s(r): return f"{r['kill']:4d} R{r['R']} O{r['O']} C{r['C']:3d} RC{r['RC']:3d} RO{r['RO']} P{r['P']} {'p' if r['g1_pure'] else '-'}{'o' if r['g1_out'] else '-'}"
        print(f"{rel:42s} {'S' if F.is_sorter else '-'} w={F.wp} N={F.N:4d} | c0: {s(r0)} | c1: {s(r1)} | max {mx[0]}@{mx[1]} | sumR={sum(Rs)} maxRO={ROm}")
