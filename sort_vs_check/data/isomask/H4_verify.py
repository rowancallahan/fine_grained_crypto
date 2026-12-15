"""Verify H4_iso.json / H4_iso_xor.json with the Lean-exact checker data/cell33/thinmask.py."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'cell33'))
import thinmask as tm
for f in ('H4_iso.json', 'H4_iso_xor.json'):
    r, ok = tm.analyse(os.path.join(HERE, f))
    print(f, 'sorter', ok, 'instances', len(r), 'isolated (twokill False)', sum(q['twokill'] is False for q in r))
    for q in r: print('  ', {k: q[k] for k in ('ver', 'i', 'kill_i', 't', 'g', 'k1', 'k2', 'conc', 'ndep', 'ncol', 'twokill', 'shapes', 'm1', 'm2')})
