"""PLACE(3,2) tighten: s with alternate solvers/encodings. usage: p32.py ENC s solver [w]"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place import problem
from exact import synth
enc, s, solver = sys.argv[1], int(sys.argv[2]), sys.argv[3]; w = int(sys.argv[4]) if len(sys.argv) > 4 else 2
N, rows, T = problem(3, w, enc)
t = time.time(); r = synth(N, rows, T, s, timeout=120, solver=solver)
print(f'PLACE(3,{w}) {enc} s={s} solver={solver}: {r[0]} ({time.time()-t:.1f}s)', flush=True)
