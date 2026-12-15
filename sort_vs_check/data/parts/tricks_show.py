"""Pretty-print B2 circuits with readable gate names (wire names a_j,b_j for n=2)."""
import json, sys
from tricks_lib import *
NAMES = {(0,0,0,0):'0',(0,0,0,1):'AND',(0,0,1,0):'x&~y',(0,0,1,1):'x',(0,1,0,0):'~x&y',(0,1,0,1):'y',(0,1,1,0):'XOR',(0,1,1,1):'OR',
 (1,0,0,0):'NOR',(1,0,0,1):'XNOR',(1,0,1,0):'~y',(1,0,1,1):'x|~y',(1,1,0,0):'~x',(1,1,0,1):'~x|y',(1,1,1,0):'NAND',(1,1,1,1):'1'}
def show(n, w, gates, outs, inames=None):
    N = n * w
    nm = inames or ['%s%d' % ('abcd'[i // w], i % w) for i in range(N)]
    nm = list(nm) + ['g%d' % k for k in range(len(gates))]
    on = {}
    for k, o in enumerate(outs): on.setdefault(o, []).append('%s%d' % (('min', 'max')[k // w] if n == 2 else 'k%d_' % (k // w), k % w))
    for k, (a, b, op) in enumerate(gates):
        print('g%-2d = %-5s(%s, %s)  %s' % (k, NAMES[tuple(op)], nm[a], nm[b], ('-> out ' + ','.join(on[N + k])) if N + k in on else ''))
    for o, l in on.items():
        if o < N: print('output', l, '= raw wire', nm[o])
if __name__ == '__main__':
    d = json.load(open(os.path.join(ROOT, 'doubling/sort2_msb.json')))['3']
    print('--- sort2_msb w=3 (17)'); show(2, 3, [tuple(g[:2]) + (tuple(g[2]),) for g in d['gates']], d['outputs'])
    d = json.load(open(os.path.join(ROOT, 'doubling/sort2_lsb.json')))['3']
    print('--- sort2_lsb w=3 (%d)' % len(d['gates'])); show(2, 3, [tuple(g[:2]) + (tuple(g[2]),) for g in d['gates']], d['outputs'])
    for w in (2, 4):
        print('--- machine sort_2_%d' % w); show(*load_machine(2, w))
