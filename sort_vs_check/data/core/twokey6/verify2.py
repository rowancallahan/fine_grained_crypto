# truth-table check of a gate list from cube2.py: sorts (outputs up to complement), and top-tie kills
# usage: python3 verify2.py w '<json gates>'
import sys, json; sys.path.insert(0, '../crazy')
import lib
from tk import fam_of, kills
w = int(sys.argv[1]); gates = [(u, v, tuple(o)) for u, v, o in json.loads(sys.argv[2])]
n, outs = lib.spec_sort(2, w); full = (1 << (1 << n)) - 1
tts = lib.evalc(n, gates)
for o in outs: assert o in tts or (o ^ full) in tts, 'output missing'
fam = fam_of(gates, n)
top, bot, seq = kills(fam, w)
print('VERIFIED sorter; gates', len(gates), 'classes', len(fam), 'top-tie kills', top, 'bottom', bot)
