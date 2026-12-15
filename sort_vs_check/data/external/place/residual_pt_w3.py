"""Point probes for n=4,w=3 residuals: usage python3 residual_pt_w3.py {R0|R1a} s timeout"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from residual_exact_w3 import family, synth, check_synth
N, rows, T = family([] if sys.argv[1] == 'R0' else [0]); s = int(sys.argv[2]); r = synth(N, rows, T, s, timeout=int(sys.argv[3]))
print(sys.argv[1], 'n=4 w=3 rows=%d s=%d:' % (len(rows), s), r[0], ('verified %s' % check_synth(N, rows, T, r[1], r[2])) if r[0] == 'SAT' else '')
