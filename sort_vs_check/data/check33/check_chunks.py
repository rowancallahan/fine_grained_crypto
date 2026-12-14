#!/usr/bin/env python3
"""usage: check_chunks.py s  -- fails loudly unless all 180 chunk logs results/s_<c>.out end with a DONE line."""
import sys
s = int(sys.argv[1]); un = 0
for c in range(180):
    ls = open(f'results/{s}_{c}.out').read().split('\n')
    d = [l for l in ls if l.startswith('DONE')]
    assert len(d) == 1 and d[0].split()[:3] == ['DONE', str(s), str(c)], (c, 'incomplete')
    assert d[0].split()[3] in ('UNSAT', 'SAT'), c
    if d[0].split()[3] == 'SAT': print('SAT chunk', c, [l for l in ls if l.startswith('SAT')])
    else: un += 1
print(f'size {s}: {un}/180 UNSAT', 'REFUTED' if un == 180 else 'NOT refuted (SAT found)')
