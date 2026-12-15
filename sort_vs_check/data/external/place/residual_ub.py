"""Upper-bound probe for R1(4,2) (both swap bits free): SAT at fixed sizes.  usage: python3 residual_ub.py s timeout"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from residual_exact import family, synth, check_synth
N, rows, T = family([0, 1]); s = int(sys.argv[1]); r = synth(N, rows, T, s, timeout=int(sys.argv[2]))
print('R1(4,2) s=%d:' % s, r[0]); 
if r[0] == 'SAT': print('verified', check_synth(N, rows, T, r[1], r[2]))
