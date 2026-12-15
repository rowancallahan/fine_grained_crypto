"""Cross-validate iso.py/iso_check.py against thinmask.py on stored families (c0 version)."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thinmask as TM
from iso import *
from iso_check import instances
import numpy as np

def to_int(arr):
    return int(''.join(str(int(b)) for b in arr[::-1]), 2)

def mine(path):
    c, cols, ok = TM.families(path); V = c['n'] * c['w']; wp = c['w']
    C = Cube(V); G = [to_int(t) for t in cols[V:]]
    S = set(G)
    tops = [i * wp for i in range(3)]
    ins = instances(C, S, tops)
    return collections.Counter((q['i'], q['t'], q['conc'], q['twokill'], tuple(q['mtypes'])) for q in ins), ok

def theirs(path):
    r, ok = TM.analyse(path)
    return collections.Counter((q['i'], q['t'], q['conc'], q['twokill'], tuple(q['shapes'])) for q in r if q['ver'] == 'c0'), ok

if __name__ == '__main__':
    fs = sys.argv[1:] or TM.files()[:12]
    for f in fs:
        a, ok = mine(f); b, _ = theirs(f)
        print(os.path.relpath(f, os.path.join(TM.HERE, '..')), 'sorter' if ok else '-', 'MATCH' if a == b else 'DIFF', sum(a.values()), sum(b.values()))
        if a != b: print('  mine', dict(a)); print(' theirs', dict(b))
