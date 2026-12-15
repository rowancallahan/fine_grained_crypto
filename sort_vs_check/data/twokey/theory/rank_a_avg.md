# Strategy (a): averaging rl over (j,c)   (scripts ranka_lib.py, ranka_test.py, ranka_ker.py, ranka_mono.py)

Setup: U = span(1, inputs, all classes of S), D = dim U - 1 - V, K_{j,c} = {f in U : f|Z(j,c) = 0}, rl = dim K - n = D(S) - D(S|Z(j,c)).
Data: 271 sorter circuits with nw <= 12 (n=2..6), exact GF(2) ranks on the full cube.

## Results
* Plain average fails at the exact target: min over circuits of mean_{j,c} rl is 1.67 (n=2, N17 (2,3)), 5.0 (n=3, N50 (3,3)) vs 4n-6 = 2, 6.  It is >= 4n-6-1 everywhere (n=2..6),
  and max rl = 4n-6 at natural nets.  Deficit of sum rl - 2w(4n-6): -2 (2,3), -6 (3,3), -2 (3,4), -2 (2,6), 0 else; it equals 2(D-(4n-6)w) at N17/N50/N17-type, i.e. it is the D deficit.
* (i) "U/inputs is spanned by the kernels": TRUE in ~all circuits tested (nw<=9: out of 40 distinct, fails only cell33/hls_3_3_all_s25 28 vs 23, s26 23 vs 21, s27 39 vs 38, rank_4_2 45 vs 44).
  Outputs themselves are in the span of kernels (combinations o+o' with equal restriction), so "every basis vector depends on a layer" is not the issue; but a single output or a
  high-degree class is in NO kernel and only combinations are.  Even when true, spanning gives sum_{j,c} dim K >= D+V+1, i.e. average rl >= D/(2w) - O(n): a factor 2 short.
  The factor 2 is the c-symmetry (an AND of layer-j bits is in K_{j,0} AND K_{j,1}, rl(j,0)=rl(j,1) in every circuit tested); it needs a basis where each element lies in >= 2 kernels, not provable
  from spanning (dims of subspace arrangements are not determined by membership counts).  Refuted variants: sum_{j,c} rl >= 2D (cell33/hls_3_3_all_s25: 47 < 56; D is large there but the kernels are not).
* (ii) telescoping through a peel order: D(S) = sum_t rl_{S_t}(j_t,c_t) + D(base).  Would give max rl >= D/w if rl were MONOTONE under restriction (rl_b(S|Z_a) <= rl_b(S), i.e. subadditive drops).
  Numerics: NOT monotone.  w=3 natural (n=2,3,4): pair drop exceeds rl_a+rl_b by 1,3,5 (= 2n-3: the base layer w=1 is cheaper than 4n-6 per layer -> boundary defect, harmless for slope).
  For w>=4 natural/machine families violations vanish (0/24..0/60) but the annealed new_2_4_N24 and new_3_4_N72 still violate (slack -1, pair (0,0),(1,0)).  Weaker "max rl >= D/w":
  fails in 2/271 (rank_3_3: 9 < 29/3; hls_3_3_all_s25: 9 < 28/3, by <1 each).
* (iii) kernel intersections: both-c kernels K_{j,0} cap K_{j,1} have dim-2n as low as -2 (n=2 min22_0: the two Z(j,c) kill different things) and K_{j,c} cap K_{j',c'} is not controlled
  from below (dim K1+dim K2 - dim U is the only general bound, useless once dim U ~ V+D).

## Verdict (exact failing step)
Even in the best case (monotone drops, proved), averaging yields only  max_{j,c} rl >= (D(S) - D(base))/w.  Then K_layer  <=>  D(S) >= (4n-6-K) w - O(1), i.e. a lower bound on the TOTAL
rank D_min(n,w) with slope 4n-6; the average inequality is the same statement as the D bound ("Phi bound" in D form; data D - (4n-6)w in {-3..0}, not a proof) and is CIRCULAR with the peel induction
D_min(n,w) >= D_min(n,w-1) + max rl.  The averaging route can only transfer K_layer to a global rank bound; it contributes no new lower bound.  Unconditional parts: rl >= n-1 per layer (outputs), D >= (n-1)w.
Also monotonicity is false (by 1 in annealed w=4 circuits), so even the transfer needs a per-step defect that accumulates over w.
