"""Exhaustive checks of the identities quoted in TRICKS.md (all on 2 or 3 bit keys)."""
import itertools
ok = True
for a, b in itertools.product((0, 1), repeat=2):
    mn, mx = a & b, a | b
    ok &= (mx == a ^ b ^ mn)                                  # max = a xor b xor min (per bit, given min)
    ok &= (mn == a ^ (a & (1 - b))) and (mx == b ^ (a & (1 - b)))   # XOR-mask form: e = a & ~b at the top bit
print('per-bit identities', ok)
# sort22 end-layer fusion: max1 = a1&~lt0 | b1&~gt0 ; min1 = d1 ^ max1
bad = 0
for a0, a1, b0, b1 in itertools.product((0, 1), repeat=4):
    A, B = 2 * a0 + a1, 2 * b0 + b1
    lt, gt = (1 - a0) & b0, a0 & (1 - b0)
    max1 = (a1 & (1 - lt)) | (b1 & (1 - gt)); min1 = (a1 ^ b1) ^ max1
    mx, mn = max(A, B) & 1, min(A, B) & 1
    bad += (max1 != mx) or (min1 != mn)
print('sort22 fused LSB mux mismatches', bad)
# tie don't-care: swap flag r only has to be right when a != b (e = d & ~r vanishes on ties)
bad = 0
w = 3
for A, B in itertools.product(range(8), repeat=2):
    bits = lambda x: [(x >> (w - 1 - j)) & 1 for j in range(w)]
    a, b = bits(A), bits(B)
    d = [x ^ y for x, y in zip(a, b)]
    # relaxed chain: s_{w-1} = b_{w-1} (raw wire), s_j = ~(a_j&~b_j) & (d_j | s_{j+1}) ; r = s_0 ; true [a<=b] only needed for a != b
    s = b[w - 1]
    for j in range(w - 2, -1, -1): s = (1 - (a[j] & (1 - b[j]))) & (d[j] | s)
    r = s
    e = [d[j] & (1 - r) for j in range(w)]
    mn = [a[j] ^ e[j] for j in range(w)]; mx = [b[j] ^ e[j] for j in range(w)]
    sm = bits(min(A, B)); sx = bits(max(A, B))
    bad += (mn != sm) or (mx != sx)
    if A == B: bad += 0
    elif r != int(A <= B): bad += 1
print('relaxed-LSB chain (b_{w-1} raw, 4w-4 gates incl. d_j) mismatches', bad, '; ties: r(a=b) =', [ (lambda A: None)(A) for A in []])
