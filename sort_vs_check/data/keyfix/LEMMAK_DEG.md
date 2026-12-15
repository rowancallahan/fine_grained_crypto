# Lemma K via ANF degree / difference functions (data, 2026-12-15)

Scripts: `lemmak_deg.py` (per family, per extreme fixing rho=(key k := c^w): ANF degrees, D_g = g xor g|rho, ranks), `lemmak_sum.py` (summary), `lemmak_mc.py`
(output-only rank / Schnorr bounds). Raw: `lemmak_deg_out/{3_2,3_3,4_2,w1}.json`. Families = exactly those of `phi_check.py` (V<=12, exact sorter, n>=3):
(3,2) 36, (3,3) 83, (4,2) 19, w=1: 10 (sort_3..12_1; one family per n). All 2n extreme fixings each. rl = rl_no of PHI.md (U_no = span(1,inputs,non-output classes)).
Notation: aff = span(1,inputs) = all functions of degree <= 1. "rk_aff(X)" = rank of X modulo aff = dim span of the degree>=2 parts of X.

## 0. Basic facts (data)
* Output degrees are family independent (they are the true sorter functions): (3,2): {2,3,3,3,5,5}; (3,3): {2,3,3,3,4,5,5,7,7}; (4,2): {4x4, 7x4}; w=1: top output deg n, e.g. (8,1): all 8.
  Non-output max degree is the same as output max degree (5-6, 7-9, 7-8; = n for w=1): the high-degree content is carried by wires of AND type; degree>=3 non-output classes: 13..1009 at (3,2).
* Best fixing rl (max over the 2n fixings), min over families / median / max: (3,2) 6/20/46; (3,3) **9**/340/445; (4,2) 6/8/190; w=1: 1..3 (1 at n=5,7,11).
  4w-2 = 6,10,6.  New data point: at (3,3) the N=50/51 twokey/newupper circuits (`circ_3_3_N50_s4`, `hit_3_3_N50_s4`, `hit_3_3_N51_{s1,s3,s4}`, `hit_3_3_N52_s3`) have best rl = 9 = 4w-3 (fixing rl's 7,7,5,5,9,9),
  below the 4w-2 floor of the (3,3) adversary data (whose PHI.md figure "10" is drop-based: drop = w+rl+slack, slack 1 there). So K=3 already at (3,3) in rl_no terms. Lowest families: (3,2) adv_sem_3_2_best (rl per fixing 4,6,4,3,4,6), (4,2) saB_s1 (6 at all 8 fixings).

## 1. Difference functions and the exact relation to rl_no
Let R: U_no -> restrictions; ker R = {u in U_no : u|rho = 0}, dim ker R = rl + w (contains the w literals x_v xor c of key k).
**Provable:** ker R subset D(U_no) (u in ker R means u = u xor u|rho = D_u), and ker R meets aff exactly in span{x_v xor c} (dim w).  Hence
  rl_no <= rk_aff{D_g : g non-output} = r_dNO <= #{non-output classes g with D_g non-affine} = n_nonaff.      (UPPER bounds)
Measured pointwise (all fixings): r_dNO >= rl 100% (216/216, 498/498, 152/152, 150/150 at w=1), n_nonaff >= rl 100%, n_drop >= rl 100%; **never equality of n_drop/n_nonaff except w=1** (n_drop<=rl: 0/216, 0/498, 0/152).
Best fixing (min over families): r_dNO 10 / 14 / 12 (>= 4w at all three; but rl there is 6/9/6), r_dAll (outputs added) 11/15/12. So the span of the D_g is large (>= 4w) but rl_no is much smaller than it: the ker R ⊂ D(U_no)
inclusion is far from tight (D_g's are not themselves in U_no|kernel; only the combinations that are literally restriction-null count).

## 2. Candidate statements
(i) "rl_no >= #{non-output g whose restriction drops degree}" -- **FALSE, wrong direction**: n_drop > rl at every fixing (3,2),(3,3),(4,2).  Counterexamples: adv_sem_3_2_best best fixing rl=6, n_drop=19 (n_nonaff 20, r_dNO 10);
  twokey/circ_3_3_N50_s4: rl=9, n_drop=18, n_nonaff=17, r_dNO=9 (here r_dNO = rl, the only family where the upper bound is tight at the best fixing); 4_2_saB_s1: rl=6, n_drop=20, n_nonaff=28, r_dNO=16.
  w=1 machine circuits: sort_5_1: rl=1, n_drop=2; sort_11_1: rl=1, n_drop=2 (n_nonaff 30). Families with huge masked content have n_drop ~ 1000 while rl ~ 46-445.  (Valid direction n_drop>=rl is only empirical; proven is rl <= r_dNO <= n_nonaff.)
(ii) Multiplicative complexity.  Output-only quantities (family independent, from F alone; all computed on F or its residual F'):
  | cell | rk_aff(F) | rk_aff(F') | diff | Schnorr maxdeg-1 | 4w-2 |
  | (3,2) | 4 | 2 | 2 | 4 | 6 |   | (3,3) | 6 | 3 | 3 | 6 | 10 |   | (4,2) | 6 | 4 | 2 | 6 | 6 |   | (n,1) n=3..8 | n-1 | n-2 | 1 | n-1 | 2 |
  rk_aff(D_f over outputs) = r_dF at best fixing = 4 / 6 / 6 (w=1: n-1 roughly; (12,1): 11); Schnorr on D_f: sch = deg-1 = 4/6/6.  These are valid lower bounds on the number of AND/non-linear gates of ANY circuit (rank argument:
  every output lies in span(aff, AND gates); degree argument: deg d needs d-1 ANDs), hence on N and on the nonlinear part of Phi, **but they bound the total/key-dependent nonlinear gate count, not rl_no**: outputs are excluded from U_no, and
  masking (PHI.md (b)) shows one can move the rank onto outputs. Numerically they are < 4w-2 except (4,2) (6 = 4w-2); (3,2): 4 < 6; (3,3): 6 < 10: **FAIL** as 4w-K with K<=2 at (3,2),(3,3) (2w and ~2w only).
  Also not pointwise below rl: r_dF > rl in 3/216 (3,2), 13/498 (3,3), 18/152 (4,2) fixings, 9/10 w=1 families at best fixing (e.g. sort_10_1: rl 2, r_dF 9, sort_12_1: rl 3, r_dF 11). So no AND-count bound derived from F gives a provable lower bound on rl_no either way.
(iii) Quadratic cross terms.  C_f = w x (V-w) matrix of ANF coefficients of x_a x_b (a in key k, b outside) of output f.
  tot_rank = sum_f rank C_f = **6 / 10 / 6 = 4w-2 exactly** at (3,2)/(3,3)/(4,2) and 2 = 4w-2 at w=1 (all n), independent of family and of k,c.  dim span{C_f}=r_span = 2 / 3 / 2 (w=1: 1); r_hor = r_col = same.
  So the *output-side* quantity matching 4w-2 on the nose exists (sum of ranks of the cross matrices), but:
  - not an inequality: tot_rank <= rl in 192/216, 389/498, 134/152 fixings (violations 24, 109, 18; w=1: n=3 equals, rest mixed);
  - at best fixing it exceeds rl on 7/83 families at (3,3) (all the N50-52 circuits above: 10 vs 9) and 3/10 at w=1 (sort_5_1, sort_7_1, sort_11_1: 2 vs 1); never at (3,2),(4,2);
  - r_span (2,3,2) is always <= rl, far below 4w-2 (so rank of the span of cross matrices is too weak).
  Provability: none -- C_f lives on outputs while U_no excludes outputs; no argument links sum rank C_f to dim ker R.

## 3. Summary: which candidate
(a) Provable lower bound on rl_no from degree/ANF data: **none found**.  Only provable relations are upper bounds rl <= r_dNO <= n_nonaff (kernel inclusion ker R subset D(U_no)) and rl >= 0 (key literals), consistent with PHI.md section 3.
(b) Numerically >= 4w-K with small K on every family: r_dNO (>=4w at (3,2),(3,3),(4,2)), n_drop/n_nonaff (>=4w, w=1: >=2), r_dAll -- all are UPPER bounds of rl, so they cannot prove lemma K and are not evidence for it;
 only tot_rank (=4w-2 exactly) is a candidate in the right spirit, and it fails as a bound at best fixing by 1 (K=3 at (3,3) via the N50-52 circuits, K=3 at w=1 machine circuits sort_5,7,11).
 Output-only MC bounds (rk_aff, Schnorr) are family independent and only 2w-3w.
Direction suggested by the data: the true carrier of rl_no is in ker R = {u in U_no vanishing on the cube}; a lower bound must produce kernel elements (e.g. g xor v with g|rho = v|rho as in phi_easy.py) from non-output wires; degree/ANF statistics of D_g overcount
(n_drop, r_dNO >> rl) because most D_g's are not combined into a restriction-null element of U_no.
