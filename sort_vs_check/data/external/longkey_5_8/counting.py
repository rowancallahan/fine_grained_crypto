#!/usr/bin/env python3
"""Existential counting bound (item 4 / 1): some spread A of n-1 thresholds (w bits) forces any B2 family computing all
[x>=a], a in A (or all clamp outputs, which determine A) to have >= s members, where
 (#families with s members) * C(s, n-1) >= C(2^w, n-1),  #families <= (16*C(s+w,2))^s ... (members counted by gate ops on earlier wires)."""
import math
def lgC(a, b): return (math.lgamma(a+1)-math.lgamma(b+1)-math.lgamma(a-b+1))/math.log(2)
def smin(w, k):
    target = lgC(2**w - 1, k)
    s = k
    while True:
        fam = s*(4 + math.log2(((s+w+2)*(s+w+1))/2)) + lgC(s, k)   # 16 ops * pairs, per member
        if fam >= target: return s
        s += 1
for w in (8, 16, 32):
    print(w, [(k+1, smin(w, k)) for k in (4, 7, 15, 63, 255) if k < 2**w - 1])
