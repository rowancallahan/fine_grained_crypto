# print node:tt for chosen nodes of a CircTest-format circuit (to fix tables in adv_prefix.py)
import json, sys
d = json.load(open(sys.argv[1])); gs = d['circuits'][int(sys.argv[2])]; n = d['n']; R = 1 << n; F = (1 << R) - 1
T = [sum(1 << r for r in range(R) if (r >> i) & 1) for i in range(n)]
for a, b, tt in gs:
    x, y = T[a], T[b]; v = 0
    for va in (0, 1):
        for vb in (0, 1):
            if (tt >> (2 * va + vb)) & 1: v |= (x if va else F ^ x) & (y if vb else F ^ y)
    T.append(v)
nodes = [int(s) for s in sys.argv[3].split(',')]
assert all(T[g] % 2 == 0 for g in nodes)
print(','.join('%d:%d' % (g, T[g]) for g in nodes))
