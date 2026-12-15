# Long-key regime (n,w)=(5,8): what a spread restriction can and cannot give (data + short proofs)

Scripts and raw outputs: `data/external/longkey_5_8/` (`lk.py` SAT/classes, `outcount*.py`, `build.py`, `sat_*.py`, `thresh*.py`, `stack.py`, `counting.py`, `*_out.txt`).
Metrics. NF_N = non-trivial classes up to complement in an SL/B2 family (Threshold.lean `N`; SAT mode `b2`, constants, literals, negations free).
NF_M = exact non-constant, non-positive-literal functions in a NAND-closed family (Fam.lean `M`; SAT mode `nand`, constants free; negated literals cost).
N <= M, so every NF_N bound below is also a NandFamBound. SAT = own encoder `lk.py` (cadical153, 120 s cap, `L` = largest UNSAT+1, `-` = timeout, bound only).
The existing NAND encoders (`data/nand/nandsat.py`) have no free constants and no family/complement mode, so a new one was written.

## 0. Setup (checked by assertion in `build.py`, `sorted_check`)
Fix n-1 keys to a_1<..<a_{n-1}, free key x. With a_0=0, a_n=2^w-1: sorted output word j (0-indexed) = median(a_j, x, a_{j+1}), j=0..n-1
(a_j is the (j)-th constant; for x between a_p and a_{p+1} word p is x, words below are a_{j+1}, words above a_j). Verified against explicit sorting.
Word j is constant on the common binary prefix of a_j,a_{j+1}; only the w - lcp_j lower bits are non-constant. Thresholds t_r=[x>=a_r] are forced
by nothing; they are only the natural intermediate.

## 1. SPREAD (one free key): verdict DATA ONLY + provable weak LB; coefficient ~0.6-0.8 (LB), <= ~1.8 (construction). FAILS to approach 3.
Provable: NF(S) >= NF(S|rho) >= #distinct non-trivial output classes of the clamp family =: D(a). It is exactly nw - sum_j lcp_j - (coincidences/literals).
Sum of the lcp's over the n+1 leaves (0, a_1..a_{n-1}, 2^w-1) of the binary trie is >= (n log2 n - 2n)-ish, so max_a D = nw - n log2 n + O(n): log n enters
with a NEGATIVE sign (distinct keys, fewer shared prefix bits is better, but the trie forces n log n of them).
D = max over a (exhaustive small, hill-climb large; `outcount_out.txt`):

| (n,w) | (3,2) | (4,2) | (3,3) | (4,3) | (5,3) | (5,4) | (5,8) | (8,8) | (16,8) |
|---|---|---|---|---|---|---|---|---|---|
| max D | 2 | 2 | 5 | 6 | 6 | 11 | 31 | 46 | 78 |
| nw | 6 | 8 | 9 | 12 | 15 | 20 | 40 | 64 | 128 |
| 3nw-w-1 (existing) | 15 | 21 | 23 | 32 | 41 | 55 | 111 | 183 | 375 |

(5,8): max a found [73,101,154,199]; even spread [51,102,153,204] also 31. Intermediates: n-1 thresholds (not forced, see 4) and e_j=[a_j<=x<a_{j+1}].
Exact NF by SAT (max over spreads a; `sat_clamp_*.txt`, `.json`):

| (n,w) | NF_N exact max over a | NF_M exact max over a | outputs D | 3nw-w-1 |
|---|---|---|---|---|
| (3,2) | 2 | 5 | 2 | 15 |
| (4,2) | 2 | 5 | 2 | 21 |
| (3,3) | 7 (a=(1,5),(2,6)) | 13 | 5 | 23 |
| (4,3) | >=8 (41 of 56 spreads, 4 unresolved) | >=13 | 6 | 32 |
| (5,3) | >=8 (9 of 35 spreads a_i>=1, 1 unresolved) | >=13 | 6 | 41 |

Construction (upper bound on the best NF of the clamp family, `build.py`: LSB-first suffix chains for thresholds, e_j, <=2 gates per output bit, hash-consed;
NF_N counted by simulation; max over 40 random spreads, w=8): m=2: 21, 3: 39, 4: 54, 5: 72, 8: 110, 16: 199 = 1.3, 1.6, 1.7, 1.8, 1.7, 1.55 per mw.
(SAT beats the construction at tiny sizes only by a few, e.g. (3,3) construction 6 for a=(2,4) vs SAT 7 for a=(1,5): the construction is for that spread.)
Verdict: coefficient of nw is <= ~1.8 (any spread I tried; generic bound of the construction is (n-1)(w-1)+n+2nw, i.e. <= 3nw+O(n)), proved LB coefficient 0.78/0.72/0.61.
It is below 3 with a large margin, so a spread restriction by itself is useless against 3nw-w-1. The residual is a w-input circuit with ~nw outputs, most bits share trie-prefix constants.

## 2. Two free keys, n-2 spread constants: DATA ONLY; provable LB = distinct outputs.
D2 = max over a of distinct non-trivial output classes (numpy, 2w variables; `outcount2_out.txt`):
(3,2) 5 of 6; (4,2) 6 of 8; (3,3) 8 of 9; (4,3) 10 of 12; (5,3) 11 of 15; (5,4) 16 of 20; **(5,8) 36 of 40** (a=[90,174,191]); (8,8) 54 of 64. Coefficient ~0.85-0.9.
SAT NF_N, spread of best D (`sat_two_*.txt`; all four hit the 120 s cap, so lower bounds only): (3,2) >=9 (a=1), (4,2) >=10, (3,3) >=11, (4,3) >=12; NF_M >=12,12,14,14.
Existing 3nw-w-1 there: 15, 21, 23, 32. These are lower bounds for the residual only; first one equals 5w-1=9 (the two-key base) at (3,2).
Construction (`build.clamp2`: ripple compare + swap + threshold chains on the sorted pair + 5-way selection; verified by truth table): (3,3) 31, (4,3) 44, (5,8) 170-218, (8,8) 303-336.
That is far above 3nw-w-1 only because the construction is naive (it is an upper bound, which here is not informative: true NF of the residual is in [36,170] at (5,8)). No provable LB beyond D2.

## 3. Stacking: bound = 3wk + L(n-k): FAILS (strictly weaker than the existing 3nw-w-1 everywhere).
Validity: zeroing k keys leaves k constant-0 words plus a sorter on the other n-k keys (output family contains the (n-k)-sorter's outputs); any NF bound L for
"every family containing the m-key sorter outputs" (here L = D(a) of the spread restriction, valid for every family) then lifts by the existing per-key step
NandFamBound m w B -> NandFamBound (m+1) w (B+3w) (BitKill.lean, needs m>=2). Spread constants on the remaining n-k-1 keys are an ordinary restriction of that family, so L applies.
w=8, best k (L = provable D-bound, hill-climb values `stack_out.txt`; L1(m)=14,20,26,31,36,..,46 (m=8),..,78 (m=16)):

| n | existing 3nw-w-1 | checker ub 5nw-n-5w-1 | stack with L_clamp (best k) | stack with two-key L2 (best k) |
|---|---|---|---|---|
| 5 | 111 | 154 | 86 (k=3) | 71 (k=2) |
| 8 | 183 | 271 | 158 (k=6) | 143 (k=5) |
| 16 | 375 | 583 | 350 (k=14) | 335 (k=13) |

Best is always k=n-2 with m=2 (3w(n-2)+L1(2)=3nw-6w+14 = 3nw-34), 25 below the existing two-key base (5w-1 = 39 vs 14). Even with the TRUE NF of the clamp family
(<= construction 21 at m=2, <= 1.8 mw in general) the stack 3w(n-m)+NF_clamp(m) <= 3w(n-m)+1.8mw < 3w(n-m)+3mw-w-1 for every m>=2, so no restriction of this type can ever improve
the existing bound: its NF coefficient is < 3 per key, the key-kill's is 3 per key plus a 5w-1 base.

## 4. Where log2 n enters: thresholds [x>=a_r], r=1..n-1 on one w-bit variable. Provable: n-2 and w-2 only; data: ~ (n-1)(w - log2 n + 2).
Provable: (i) the n-1 functions are distinct, non-constant; at most one ([x>=2^(w-1)]) is a literal: NF >= n-2. (ii) a threshold with a_r odd... depends on all w variables so >= w-1 members
(read-once chain bound). (iii) no better: thresholds with a_r=2^r lie on one chain (all prefix ORs), so cost can be ~w for n-1 = w-1 thresholds; any lower bound must use the adversary's choice of A.
(iv) Existential counting (`counting.py`): some A needs s members with (16*C(s+w,2))^s * C(s,n-1) >= C(2^w,n-1): at w=8 this gives only n-1 (trivial); at w=32 it gives 9, 15, 28, 97, 316
for n=5,8,16,64,256: ~(n-1)(w-log2 n)/(2 log2(nw)), a log n appears only as w - log2 n and with a 1/log denominator.
Exact (SAT, all A, `thresh_sat_out.txt`, `thresh_spot_out.txt`): max_A NF_N for n-1 thresholds: w=3: 4,5,6 (n-1=2,3,4); w=4, n-1=2: 6. Random A spot checks (w=4,5): SAT 4-9,
suffix chain 4-11: the suffix chain is optimal or within 1-3 above it.
Construction (suffix chain: [x>=a] = a_i? x_i&T' : x_i|T', LSB first; hash-consing shares equal suffixes): cost = #distinct nontrivial (l, a mod 2^l), l>=2. Adversary's best A at w=8
(random search, lower than the true max): n-1=4: 26, 7: 43, 15: 78, 31: 137, 63: 222, matching (n-1)(w - log2 n) + ~2n. MSB-first trie (eq/gt pairs) costs 2 per trie node and is worse (44..316).
So the thresholds cost ~ n(w-log n) i.e. the same order as the clamp outputs; **nothing here exceeds 1 per bit of nw, and the log n appears as a subtraction (w - log n), not an additive n log n gain.**

## Overall verdict
- A term that exists only when 2^w >= n: yes, but of the form nw - n log2 n + O(n) (outputs D) with coefficient < 1 of nw, in the lower bound; there is no provable term +c n log n.
- Spread (item 1) and two-key spread (item 2): data only, coefficients 0.6-0.9 (LB), <= 1.8 (UB); <= 3 always, as expected. Stacking (3): fails; the 3nw-w-1 bound is not improved at (5,8),(8,8),(16,8), and cannot be by any bound of this type.
- A log n gain would need a restriction whose residual is NOT a constant-padded one-key function: e.g. keys restricted to a common high prefix leaving ~log n bits of ordering information per key (rank/permutation structure of n keys on log n bits has NF ~ n log n only if sorters of
  short keys (w'=log n) cost >= n log n members, which is exactly the sorting-network-sized claim and is not provable here).
Caveats: SAT rows for (4,3),(5,3) partial (listed), two-key SAT lower bounds only (timeouts); hill-climb values are lower bounds on the max over a.
