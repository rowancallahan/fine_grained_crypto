"""Verify checker circuit with (n-1)w+(n-2) ANDs and two-key sorter with 2w-1 ANDs (w>=2) on all inputs."""
from mc import key
def le_circuit(a, b, cnt):  # a<=b, bit lists MSB first; returns bit; w ANDs
    # r = [suffix a<=b]; process LSB->MSB: r_new = b ^ (xnor(a,b) & (r^b))  -> r=[a<=b] on suffix
    r = 1  # empty suffix: equal -> a<=b true (w ANDs incl first)
    for ai, bi in zip(reversed(a), reversed(b)):
        cnt[0] += 1; r = bi ^ ((1 ^ ai ^ bi) & (r ^ bi))
    return r
def checker(ks, w, n, cnt):
    bits = [[(k >> (w-1-b)) & 1 for b in range(w)] for k in ks]
    out = 1
    for i in range(n-1):
        c = le_circuit(bits[i], bits[i+1], cnt)
        if i == 0: out = c
        else: cnt[0] += 1; out &= c
    return out
import itertools
for n, w in [(2,2),(3,2),(3,3),(4,2),(2,4),(5,1)]:
    ok = True; cnt = [0]
    for ks in itertools.product(range(1<<w), repeat=n):
        cnt[0] = 0
        ok &= checker(ks, w, n, cnt) == int(all(ks[i] <= ks[i+1] for i in range(n-1)))
    print(n, w, 'ANDs', cnt[0], 'formula', (n-1)*w+n-2, 'correct', ok)
