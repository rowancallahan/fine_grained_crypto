"""Natural insertion-sort comparator network on n keys of w bits -> keyfix SL json (nat_n_w.json).  usage: nat.py n w"""
import sys, json
n, w = int(sys.argv[1]), int(sys.argv[2]); V = n*w
G = []
XOR=[0,1,1,0]; AND=[0,0,0,1]; OR=[0,1,1,1]; GT=[0,0,1,0]   # (a,b): a&~b
def g(op, a, b): G.append([op, a, b]); return V+len(G)-1
def cmpx(A, B):   # returns (min,max) bit lists, MSB first
    # lt = A<B computed from LSB up: lt = (~a&b) | (~(a^b) & lt_prev)
    lt = None
    for j in reversed(range(w)):
        a, b = A[j], B[j]
        l = g([0,1,0,0], a, b)           # ~a & b
        if lt is None: lt = l
        else:
            e = g([1,0,0,1], a, b)       # xnor
            t = g(AND, e, lt); lt = g(OR, l, t)
    mn, mx = [], []
    for j in range(w):
        d = g(XOR, A[j], B[j]); m = g(AND, d, lt)  # swap-mask bit: if A<B keep... mn = B ^ (d & lt)?? mn=A if lt else B
        # mn = B ^ (d & lt) ; mx = A ^ (d & lt)
        mn.append(g(XOR, B[j], m)); mx.append(g(XOR, A[j], m))
    return mn, mx
keys = [[i*w+j for j in range(w)] for i in range(n)]
for i in range(1, n):          # insertion: bubble key i down
    for p in range(i, 0, -1):
        keys[p-1], keys[p] = cmpx(keys[p-1], keys[p])
out = [x for k in keys for x in k]
json.dump(dict(n=n, w=w, gates=G, outputs=out), open(f"nat_{n}_{w}.json", "w"))
