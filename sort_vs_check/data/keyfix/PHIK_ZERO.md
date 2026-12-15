# PhiLemmaK with the 0^w side only (data, 2026-12-15)

Script `phik_zero.py` (library `phi.py`), raw output `phik_zero_out.txt` / `phik_zero_out.json` (per family: rl_no at the 0^w fixing and the 1^w fixing of every key, and the same for the dual family).
Families: all stored exact sorter families with V<=12, n>=2 (213), the set of `phi_check.py`/`lemmak_deg.py`, including the 14 `twokey/newupper` (circ_*/hit_*) circuits at (3,3) and the masked/adversary families.
NOTE: `twokey/newupper/` is on `main` but not on `lead/k8-column`; to reproduce run `git checkout origin/main -- sort_vs_check/data/twokey/newupper` first (not committed here). Without it (3,3) gives 10 instead of 9.
rl_no = dim ker(restriction on span(1, inputs, non-output classes)) - w (same as `rl_noout`, = Lean `rlNo`/`rlNo_eq`). Run time 17 s.

## Dual check: YES, WLOG
f -> not f(not x) (applied to every wire; classes up to complement) maps the family S to a family S^d that is still an exact sorter family (same output class set: complementing all key bits reverses the key order and complements the bits, so the outputs are the outputs, permuted),
and U_no(S^d) = U_no(S) o (x -> not x), so the restriction "key k := 1^w" on S corresponds to "key k := 0^w" on S^d with the same kernel dimension. Verified on all 213 families: rl_no(S^d, k, 0) = rl_no(S, k, 1) and rl_no(S^d, k, 1) = rl_no(S, k, 0) for every key k (0 violations).
Consequence: max over keys of the 1-side value of S equals max over keys of the 0-side value of S^d. So for a quantifier over a dual-closed family class, "exists key with 0-side rl >= 4w-K" is NOT implied by the both-sides statement for the same S (S can be good only on the 1-side), but it holds for min over (S or S^d), i.e. the 0-side statement for all S is equivalent to the both-sides statement "max over keys,c of rl >= 4w-K" for all S of the class AND its dual **only if** the min over S of max(a(S), a(S^d)) is attained... precisely: PhiLemmaK_0 for all S  <=>  for all S: max_k rl0(S)>=4w-K; applying this to S^d gives max_k rl1(S)>=4w-K as well, so PhiLemmaK_0 for the dual-closed class implies the both-sides statement for each S with the stronger max(a0,a1)>=..., but not conversely (the both-sides statement for S is only max(a0,a1)>=4w-K). Hence the 0-side lemma is genuinely stronger than the both-sides lemma at S, equal in strength to "min(a0(S),a1(S)) >= 4w-K" (i.e. both sides separately) on dual-closed classes. WLOG does not remove the extra requirement.
(Lean caveat: IsWire is exact membership; the dual outputs are complemented, so the dual of a Lean SL family needs complement closure of SL; classes are fine.)

## Per cell: min over families of max over keys
| cell | #fam | min-max 0-side (family) | min-max both sides | min over fams+duals of 0-side | 4w-minmax0 | 4w-minmaxboth |
|---|---|---|---|---|---|---|
| (3,1) | 1 | 2 (sort_3_1) | 2 | 1 | 2 | 2 |
| (3,2) | 36 | **4** (adv_sem_3_2_best) | **6** (same) | 4 | **4** | 2 |
| (3,3) | 83 | **9** (twokey/newupper/circ_3_3_N50_s4) | 9 | 8 | 3 | 3 |
| (3,4) | 17 | 11 (newupper/circ_3_4_N72_s21) | 14 (newupper/hit_3_4_N76_s22) | 11 | 5 | 2 |
| (4,1) | 1 | 2 | 2 | 2 | 2 | 2 |
| (4,2) | 19 | 6 (adv_phi_out/4_2_saB_s1) | 6 | 6 | 2 | 2 |
| (4,3) | 7 | 12 (layermenu/bestZ_4_3) | 12 | 12 | 0 | 0 |
| (5,1) | 1 | 1 | 1 | 1 | 3 | 3 |
| (5,2) | 1 | 7 | 7 | 7 | 1 | 1 |
| (6,1) | 1 | 2 | 2 | 2 | 2 | 2 |
| (6,2) | 1 | 10 | 10 | 10 | -2 | -2 |
| (7,1) | 1 | 1 | 1 | 1 | 3 | 3 |
| (8,1) | 1 | 3 | 3 | 2 | 1 | 1 |
| (9,1) | 1 | 1 | 2 | 1 | 3 | 2 |
| (10,1) | 1 | 2 | 2 | 2 | 2 | 2 |
| (11,1) | 1 | 1 | 1 | 1 | 3 | 3 |
| (12,1) | 1 | 3 | 3 | 3 | 1 | 1 |
| (2,w), w=1..6 | 1,3,13,6,11,5 | 0,1,4,7,7,10 | 0,1,4,7,8,10 | same | 4,7,8,9,13,14 | 4,7,8,9,12,14 |
(full table incl. family names: `phik_zero_out.txt`). The 0-side value differs from both-sides only at (3,2) (4 vs 6, adv_sem_3_2_best), (3,4) (11 vs 14), (9,1) (1 vs 2), (2,5) (7 vs 8).

## Smallest K consistent with all data (max over cells of 4w - minmax)
| w | n>=3 cells: 0-side | both sides | 0-side with duals added | n>=2 incl. two-key cells |
|---|---|---|---|---|
| 1 | 3 (sort_5,7,11_1) | 3 | 3 | 4 (n=2 rl=0) |
| 2 | **4** ((3,2) adv_sem_3_2_best, rl 4) | 2 | 4 | 7 |
| 3 | 3 ((3,3) N50 circ) | 3 | **4** ((3,3), dual of that circuit has 0-side 8) | 8 |
| 4 | 5 ((3,4) circ_3_4_N72_s21, rl 11) | 2 | 5 | 9 |
| 5,6 | only n=2 data | | | 13, 14 |

So the 0-side only version needs K=4 (w=2), K=4 (w=3 once duals are included; 3 on stored families only), K=5 (w=4), K=3 (w=1), versus PHI.md's both-sides K=3. The 0-side K is not bounded by 3 on the data, and it appears to grow with w at (3,w): 4w-minmax0 = 4,3(4),5 for w=2,3,4 (the (3,4) data are weak circuits, N=72-76, so this may be an artifact of the family search being much less adversarial there).

## Warning: n=2 cells
PhiLemmaK as stated includes n=2 (`2 <= n`). The stored two-key families have rl_no (max over keys, either side) = 0,1,4,7,7,10 for w=1..6, i.e. about 1.7w, far below 4w-K for any fixed K (4w-minmax = 4,7,8,9,12-13,14). The n=2 families are best known circuits, not worst case, but nothing in the data supports the lemma for n=2, w>=2 with constant K; the lemma would be safe only for n>=3 (K=3 both sides, K>=4 0-side per above). Check whether the Lean statement should read `3 <= n`.
