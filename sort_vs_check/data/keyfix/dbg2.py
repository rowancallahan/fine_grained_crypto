import kadv_all as K, collections, sys
log = []
orig_add = K.MF.add
names = {}
def nm(F, t):
    if t in F.var: return 'x%d' % F.var.index(t)
    if t == 0: return '0'
    return names.setdefault(t, 'g%d' % len(names))
def add(self, op, a, b, allow_lost=False):
    st = self.status(self._t(op, a, b))
    if st == 'lost' and self.grow:
        t = self._t(op, a, b); why = []
        for i, key in enumerate(self.rkeys(t)):
            if key in self.rtriv[i]: why.append((i, 'triv'))
            elif key in self.rcls[i]: why.append((i, 'dup'))
        log.append((op, nm(self, a), nm(self, b), why, allow_lost))
    r = orig_add(self, op, a, b, allow_lost)
    if r is not None and r not in names and r not in self.var: nm(self, r)
    return r
def _t(self, op, a, b):
    if op == 'xor': return a ^ b
    i, j = op; return (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
K.MF._t = _t; K.MF.add = add
n, w = map(int, sys.argv[1:3])
try: K.build(n, w, 0)
except Exception as e: print(e)
import itertools
for l in log[:15]: print(l)
print(len(log))
print(collections.Counter((l[0] if l[0]=='xor' else 'and', tuple(sorted(set(x[1] for x in l[3])))) for l in log).most_common())
print('----- after grow')
