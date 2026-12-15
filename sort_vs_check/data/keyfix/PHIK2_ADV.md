# PhiLemmaK2 adversary: minimise score(S) = max over keys k, sides c of rl_no(S,k,c)  (2026-12-15)

Scripts: `phik2.py` (library: Ev2, rl_no for all 2n fixings, live-cone reduction), `phik2_survey.py` (all stored families, out `phik2_survey_out.json`),
`phik2_anneal.py` (gate-level anneal, weak), `phik2_cls.py` (class-level anneal: re-realise a gate with fresh gates / delete a gate and re-realise dependents),
`phik2_aff.py` (class-level anneal where ALL affine functions are free wires, plus a "product + affine" move), `phik2_gadget31.py` (coordinator's (3,1) gadget), `phik2_mono.py` (monotonicity check).
Best families (all pass `verify_sl.py`: SLvalid, sorter_exact; re-scored by `phik2.Ev2`): `phik2_best/best_{3_2,3_3,4_2,4_3}.json`, `phik2_best/gadget_3_1.json`. Raw runs in `phik2_out/`.
Needs `git checkout origin/main -- sort_vs_check/data/twokey/newupper` for the (3,3) seed (not committed).

## Monotonicity (rigorous, and checked)
rl_no(S,k,c) = dim ker(restriction | U_no) - w, U_no = span(1, inputs, non-output classes of S).  If S ⊆ S' (same outputs), U_no ⊆ U_no', and ker on U_no = ker on U_no' intersected with U_no, so
dim ker only grows: **rl_no is monotone non-decreasing in the family**.  Numerically: 800 random supersets (1-6 random extra gates) of four best families, 0 violations of any of the 2n values (`phik2_mono.py`).
Consequences: (i) only minimal families matter, i.e. the live cone of the outputs (dead wires, extra non-output wires, duplicated outputs/classes can never lower the score); (ii) the score depends only on the SET of
non-output non-affine classes: affine wires (XOR chains of inputs) are free (they add nothing to span(1,inputs,.)), and outputs are excluded; (iii) only the choice of which functions are non-output intermediates matters,
not the circuit that realises them.  So (b) "add redundant wires" is useless; and (c) "different comparator implementations" matter only through the class set they produce.

## Results (score = max_{k,c} rl_no; both sides, all keys)
| cell | min score found | per (k,c) rl | family | 4w-score (implied K') | K <= w+2 ok? (needs score >= 3w-2) | stored-family best before |
|---|---|---|---|---|---|---|
| (3,1) | **0** | all 0 | `gadget_3_1.json` (coordinator's gadget; annealer `phik2_aff` rediscovers 0 from sort_3_1 in <10 s) | 4 | needs >=1: FAILS (K'=4 > w+2=3; the `PhiLemmaK2 3` statement is false at (3,1)) | 2 |
| (3,2) | **5** | 4,5,4,4,4,5 | `best_3_2.json` (N=27; from adv_sem_3_2_best, class-level anneal, 5 of 6 runs stuck at 5) | 3 | needs >=4: OK | 6 |
| (3,3) | **9** | 7,7,5,5,9,9 | `best_3_3.json` = newupper circ_3_3_N50_s4 (no improvement found) | 3 | needs >=7: OK | 9 |
| (4,2) | **5** | 5 x8 | `best_4_2.json` (N=47; anneal from adv_phi_out/4_2_saB_s1, T0=1.5, wsum=0.1; 1 of 4 runs) | 3 | needs >=4: OK | 6 |
| (4,3) | **12** | 12,8,10,10,10,10,8,12 | `best_4_3.json` = layermenu ls_4_3_s1 (not attacked: V=12 too slow; no improvement) | 0 | needs >=7: OK | 12 |
So K' = 4 at (3,1), 3 at (3,2),(3,3),(4,2) and <=0 at (4,3) (the (4,3) value is only the stored best, not adversarial).  K <= w+2 holds at the four requested cells with large slack (found scores 5,9,5,12 vs thresholds 4,7,4,7)
but a K=3 lemma already fails at w=1 (score 0 < 4w-3 = 1), so K' >= 4 there.  Per-key Phi drop = w + score >= 5w - K'.

## What was and was not achieved
* Stored families were not adversarial: the new class-level anneals gained 1 at (3,2) and (4,2) (6 -> 5), nothing at (3,3), (4,3).  The gate-level annealer (`phik2_anneal.py`) finds nothing: resynthesis keeps the class set fixed.
* The (3,1) zero-score gadget (a01=x0^x1, a02=x0^x2, gg=a01&a02, mj=gg^x0, par=a01^x2, AND3=mj&par, OR3=mj|par; only non-output non-affine class gg) is a hand design;
  the affine-free annealer reaches score 0 at (3,1) from the standard sorter, but from the stored w=2,3 seeds it stays at the plateau (5 / 9 / 5): the XOR-heavy w=2,3 gadgets were NOT found in the time available.
  Scaling in w is therefore not determined: data points (w, best known score) = (1,0), (2,5 at n=3 / 5 at n=4), (3,9 at n=3), i.e. consistent with ~4w-3 but from non-adversarial seeds; the gadget at w=1 shows the seeds are far from optimal, so the true w>=2 minimum may be much lower.
* Suggested next step: build the w=2 family by hand: top-bit outputs by the (3,1) gadget, lower bits by XOR-swap products p_j = (a_j^b_j)&g with g from affine-mixed inputs, so that every non-output non-affine class involves bits of all three keys (survives any single-key fixing); then feed to `phik2_aff.py`.
