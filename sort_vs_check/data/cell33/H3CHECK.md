# H3 counterexample check and the single-top-kill hypothesis (S)

Scripts: `h3check_impl2.py` (independent implementation), `s_hyp_stats.py`, `kill_survey.py`.
Data copied here: `h3_lift_3_3_1_i0.json` (helper H3), `h4_iso.json`, `h4_iso_xor.json` (k2 H4).

## (a) H3 is a genuine counterexample to ThinMaskedOpen3 / IsolatedMaskXorOpen -- CONFIRMED
`h3check_impl2.py` was written from the Lean source and shares no code with `thinmask.py` / `kf.py`
(own bit order, own N, SL, IsSort, KSet, Masked, TwoKill).  Output: `h3check_impl2.out`.
* SL: every one of the 1317 gates is `op(u,v)` of wires that are atoms or earlier members (1304 distinct members).
* IsSort: all 512 inputs, keys ascending, rearrangement; all 9 outputs are members of S.
* N(S) = 1293.  Single-top kills (i,c): (0,0)=657, (0,1)=165, (1,0)=15, (1,1)=39, (2,0)=13, (2,1)=28.
* i = 0: S2 = S|top0:=0, N(S2) = 636, kill 657 >= 3.  For both orders (a,b) = (1,2), (2,1) there are exactly two
  admissible (g, t) (t = 3 and t = 6): non-trivial, non-Sym2, collapse condition for both c, |KSet| = 3, and
  Masked t' false (S2|t:=0).  Both have k1 = N(S2) - N(S2|t:=0) = 3, TwoKill = False.
* Conclusion: N(S2|a:=0|b:=0) = 632, so N(S2) - 632 = **4 < 5**.  The Lean statement fails.
* `thinmask.py` on the same file (`h3check_thinmask.out`): 2 counterexamples (t = 3, 6; conc 4), same numbers.
* For i = 1, 2 the hypotheses also hold (one masked t each) but with conclusion kill 646 / 648.
* ThinMaskedAdapt at i = 0: of the 2 admissible (g,t,t') per order, 0 have |KSet| >= 4, unmasked, or TwoKill
  (`--all` run).  So H3 also refutes ThinMaskedAdapt as stated (at i = 0, c = 0).  It is excluded by (S) like the rest.

## (b') Hypothesis (S): all single-top kills <= 3 (both c), tested on the known isolated examples
(S) := for all i', c: not (N(S|top_i':=c) + 4 <= N S).  Output: `s_hyp_stats.out`.

| family | N(S) | kills (i,c) c=0 / c=1 | satisfies (S)? |
|---|---|---|---|
| isolated_example_and (ours) | 53 | 16,15,13 / 18,18,17 | no |
| isolated_example_xor (ours) | 57 | 16,15,13 / 18,18,16 | no |
| H4_iso (AND mask) | 82 | 54,46,31 / 22,31,35 | no |
| H4_iso_xor | 83 | 54,46,31 / 22,30,34 | no |
| H3 lift | 1293 | 657,15,13 / 165,39,28 | no |

(So every known isolated family violates (S): the multiplexing layers put kill >= 15 on every top.)

Stored `thinmask.out` instances: 3670 INSTANCE lines (3612 sorter + 58 flagged NOT-sorter), 76 files.
* Instances satisfying (S): **0** (every file has max single-top kill >= 8; smallest such maximum over files is 8).
* Isolated (twokill False) instances in the store: 0.  Min conclusion kill over all instances: 9.
* So (S) is vacuous on the stored data: it neither helps nor hurts the instances; they were all handled by the
  kill >= 4 branch (claimB8_kill) anyway.

## (c') Does (S) still allow an isolated family?  Not found; observations
* **Monotonicity (proved by hand, easy):** adding a gate f to a family never decreases any single-top kill.
  (kill = N(S) - N(rho S).  If f is trivial or its class is already present, neither count changes; else N(S) goes up by
  1 and N(rho S) by at most 1.)  Hence (S) holds for a family only if it holds for the cone of its outputs (a sorter
  circuit): S-satisfying sorter families exist iff sorter CIRCUITS with all six kills <= 3 exist, and the
  smallest-kill candidates are the lean ones.
* Survey of stored sorter circuits (`kill_survey.out`): w=2 (31 circuits): min over circuits of max kill = 7;
  w=3 (81 circuits): the only ones with max kill <= 3 are `keyfix/isoadv_3_3_{dce,ordinary}.json` (N = 762) with all six
  kills exactly 2.  These satisfy (S) but have kill < 3, so ThinMaskedOpen3's hypothesis `kill >= 3` fails
  (they fall in the proved kill <= 2 branch).  With `thinmask.py --nohyp` their instances are all TwoKill = True,
  conclusion kill >= 10.
* No S-satisfying family with some kill exactly 3 and an isolated (not TwoKill) masked instance was found.  Since
  kill rises by 0 or 1 per added gate one could try to tune isoadv-type families up to kill exactly 3, but no such
  construction was attempted beyond the survey.  Status: isolation under (S) is OPEN, consistent with the
  data, not proved impossible.  All known isolation constructions (mux of Gen/Spec) force kill >= 15.
