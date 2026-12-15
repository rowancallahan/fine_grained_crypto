# Strategy (f): information / counting via the GF(2)-span of the family (status: robust invariant found, reduction rigorous, key lemma UNPROVED)

Scripts: `strategy_f.py` (rank-loss of any family json), `strategy_f_out.py` (outputs-only part), `strategy_f_net.py` (network sorters).
Run: `python3 strategy_f.py plain_3_3.json adv_3_2_0.json gen_3_3_1000_0.json ../layermenu/best_3_3.json ../cell33/circuits/hls_3_2_top_s3.json`.

## Definitions
Family S (SL, contains an (n)-sorter). U = GF(2)-span of the truth tables of {1, inputs, all gate wires}. rho = {key k := c}, c in {0^w,1^w}.
R(S) = dim U - 1 - nw  ("rank-complexity", <= N(S); equals number of wires independent of earlier ones; XOR gates of earlier wires add nothing).
rl(k,c) = dim U - dim U|rho - w   (= dim{f in U : f|rho = 0} minus the w input bits of key k, which always lie in this kernel up to constants).

## Claim F0 (rigorous, elementary): R(S) >= R(S') + rl, where S' = restriction, which contains an (n-1)-sorter on the remaining keys.
Proof: U|rho is the span of the restricted wires and contains the remaining inputs, so dim U|rho - 1 - (n-1)w >= R_min(n-1,w);
dim U = dim U|rho + rl + w. Hence  R_min(n,w) >= R_min(n-1,w) + max_{k,c} rl.  Masked/XOR-padded families are harmless:
rank is invariant under XOR masks (mask m and W = a^m are both in U, so a is in U). N >= R always, so R-bounds are N-bounds.
(Monotone in U: ker(U) contains ker of any subspace, so only outputs are guaranteed; see F2.)

## Claim F1 (key lemma, wanted): every sorter family has max_{k,c} rl(k,c) >= 4w - K.   STATUS: unproved.
Data (strategy_f.py; ALL families, including the masked ones that cap the designated key at 2w in class-loss):
| family | rl per (key,value) | max | 4w-2 |
|---|---|---|---|
| plain_3_2 / best_3_2 / plain_4_2 | 6..8 | 8 | 6 |
| plain_3_3, best_3_3, hls_3_3 | 8..14 / 8..12 / 9..17 | 14/12/17 | 10 |
| net (3,4),(4,3),(4,4),(3,5) | 10..16, 8..12, 10..16, 12..20 | 16,12,16,20 (=4w exactly for the shortest) | 14,10,14,18 |
| net (5,2),(5,3), bubble (4,2),(4,3) | up to 13, 19, 12, 18 | grows with n (key sits in several comparators) | 6,10,6,10 |
| hls_3_2_top_s3 (N=30) | 6,6,6,6,7,7 | 7 | 6 (tight per key) |
| adv_3_2_0 / adv_3_3_0 / adv_4_2_0 (masked, designated key class-loss 2w) | designated key: 36 / 75,79 / 81 | 37 / 107 / 95 | 6/10/6 |
| gen_3_3_1000_0, gen_4_2 (all keys masked) | 445 (every key) / 190 | | 10 / 6 |
So the span invariant DOES see through the masking that defeated strategies b, c, d, g: for the designated key of adv_* rl is 36 >> 2w, and
for gen_* (every key masked, class-loss Z = 2..3w, no verified bound) rl is huge for every key. Caveat: for the masked families
R = dimU-1-nw (47, 131, 138, 57, 502, 247) is tiny relative to N (327..1762): the family is mostly linear junk, which is exactly why the invariant is robust, but it also
means F0/F1 bound R, not N, so the final N bound is only N >= R_min(n,w).
Lowest per-key value on natural families is below 4w-2 (best_3_3: 8, 10, 12; net(4,3): 8..12), so the adaptive choice of (k,c) is needed (the loss is max over keys).

## Claim F2 (outputs alone) -- FAILS as a proof source (counterexample = `strategy_f_out.py`)
Take U_out = span(1, inputs, true sorted outputs). ker(U) >= ker(U_out) holds, but ker(U_out) - w = w exactly for all (n,w) tested
(2..5, 2..4): only the w min (or max) output bits vanish; rank of the outputs mod inputs is (n-1)w, e.g. 2,4,6 for w=2 (n=2,3,4).
Reason: bitwise lo_j + hi_j = x_j + b_j, XOR of a sorted pair is linear, so outputs reveal no comparison information linearly; the other 3w of rl must
come from NON-output wires, i.e. from the circuit structure (each wire = op(u,v) of earlier wires), not from a counting/dimension argument on the function table.
A pure information/dimension (distinguishing-set) argument therefore cannot give more than w + w (outputs + inputs) = the known a = 2.
What would be needed (not found): a gate-structure statement of the form "the nonlinear (AND-type) wires needed to produce y_{i,j}|rho0 = R_{i-1,j} and the
comparison of k against the rest lie in ker" -- this is a multiplicative-complexity lower bound for sorting, with no known elementary proof.

## Consequences if F1 were proved
* F0+F1 give R_min(n,w) >= R_min(3,w) + (n-3)(4w-K). Natural networks achieve R(n,w) exactly with rl = 4w at n = 3,4 (so a = 4 is the ceiling of this invariant at small n;
  a = 5 (`sorter_ratio_of_lin_five`) is NOT supported: rl = 4w for net(4,3), net(4,4), best_3_3; growth beyond 4w appears only for n >= 5).
* The rank base is R_min(3,w) = 6w (best_3_3 R = 18 = 6w, net_3_4: 24), far below the checker (~4nw - 4w), so a bound N >= R gives ratio ->1 only; it does not give
  KeyStepLin 5 8 16 3, nor a strict separation by itself.
## Verdict
Reduction F0 rigorous and mask-robust; F1 holds numerically on every stored family but no proof; F2 shows dimension counting on outputs cannot supply it. Not Lean-formalised.
Best (a,K) from this route: a = 4 at rank level only, unproved; nothing proved beyond a = 2.
