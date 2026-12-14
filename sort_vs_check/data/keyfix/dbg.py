import kadv_all as K, collections, sorter as S
cnt = collections.Counter()
orig = K.MF.status
def st(self, t):
    r = orig(self, t)
    if r == 'lost':
        for i, key in enumerate(self.rkeys(t)):
            if key in self.rtriv[i]: cnt[('triv', i)] += 1
            elif key in self.rcls[i]: cnt[('dup', i)] += 1
    return r
K.MF.status = st
try: K.build(3, 2, 0)
except Exception as e: print(e)
print(cnt.most_common(20))
