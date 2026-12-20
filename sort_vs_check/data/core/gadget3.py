"""One level of the three-key sorter in the middle of long keys (MSB-first), as a gadget:
inputs = this level's bits (a,b,c) + incoming order state; outputs = the 3 sorted bits at this
level (+ outgoing state). Care rows = valid states only. usage: gadget3.py ENC PART G0 T
ENC: E1 = per pair (L_ij, G_ij) [key_i < key_j decided, key_i > key_j decided; 00 = tied], 6 bits.
     E2 = per pair (T_ij, D_ij) [tied flag, direction key_i<key_j; D don't-care when tied], 6 bits.
PART: out (3 sorted bits only) | full (3 sorted bits + next state) | state (next state only)."""
import sys, itertools
from chain_core import mincost_rows
ENC, PART = sys.argv[1], sys.argv[2]; G0=int(sys.argv[3]); T=float(sys.argv[4])
P=[(0,1),(0,2),(1,2)]
def weak_orders():
    res=set()
    for r in itertools.product(range(3),repeat=3):
        vals=sorted(set(r)); res.add(tuple(vals.index(x) for x in r))
    return sorted(res)   # rank vectors with ties (13)
WO=weak_orders(); assert len(WO)==13
def enc_state(rk):
    s=[]
    for i,j in P:
        if ENC=='E1': s+=[int(rk[i]<rk[j]), int(rk[i]>rk[j])]
        else: s+=[int(rk[i]==rk[j]), (None if rk[i]==rk[j] else int(rk[i]<rk[j]))]
    return s
rows=[]; outs=[]
for rk in WO:
    for bits in itertools.product((0,1),repeat=3):
        key=[(rk[i],bits[i]) for i in range(3)]
        srt=sorted(range(3),key=lambda i:key[i]); o=[bits[i] for i in srt]
        vals=sorted(set(key)); nrk=tuple(vals.index(k) for k in key)
        st=enc_state(rk); nst=enc_state(nrk)
        # E2 input: D is don't-care when tied -> enumerate both values as rows (outputs must work for both)
        ins=[st]
        if ENC=='E2':
            ins=[[]]
            for x in st:
                ins=[p+[v] for p in ins for v in ((0,1) if x is None else (x,))]
        for s_in in ins:
            rows.append(list(bits)+s_in)
            outs.append({'out':o,'full':o+nst,'state':nst}[PART])
print(f'gadget3 {ENC} {PART}: inputs={len(rows[0])} care rows={len(rows)} outputs={len(outs[0])}',flush=True)
r=mincost_rows(len(rows[0]),rows,outs,G0=G0,T=T)
print('RESULT',ENC,PART,r,flush=True)
