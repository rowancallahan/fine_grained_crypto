# Weighted count for the three-key top step (CRAZY_TESTS idea 1(b) transplanted)

Verdict: **INCONCLUSIVE.** Nothing proved; no Lean. Uncertified solver results (CaDiCaL via pysat, HiGHS via scipy).
Scripts: `data/core/weighted/` (`common.py`, `gen1.py`, `gen22.py`, `compose.py`, `close.py`, `feats.py`,
`milp.py`, `advsort.py`, `shrink.py`, `topfirst.py`). Pickles in session scratch (not committed).

## Set-up
- Step tested: Phi(F) - Phi(F | a0=b0=c0=c) >= 8 for some c in {0,1}, every family F at w >= 2;
  base Phi >= 6 on every w=1 family. Phi = sum of per-class weights in [0,1]; the choice of c is binary (MILP).
- Weights: one per (w, function) ("fn"), and coarse feature rules (`feats.py`: top-pure, number of top bits in
  the support, is-output, output level, levels, degree, support size).

## Data (closed under both top ties)
| w | source | families |
|---|---|---|
| 1 | SORT(3,1): all 6-gate (6) and 7-gate (324) irredundant, 8-gate sample (3000) | 3330 |
| 1 | residuals of w=2 families | 1045 |
| 2 | composed: 3 compare-exchange steps (6 networks) x pool of 34 SAT SORT(2,2) circuits (9 and 10 gates) + repo json | 2998 |
| 2 | residuals of w=3 | 6 |
| 3 | composed from the repo SORT(2,3) (17 gates), 6 networks | 6 |
Also counted, not reloaded: the 139 stored 3-key families of `BOTTOM_KILL.md` (top kill >= 12 on all).

## Numbers
- Plain class count, best top tie: w=2 kill 15..23 (histogram 15:14, 16:93, 17:387, 18:830, 19:937, 20:556,
  21:160, 22:26, 23:1); w=3 kill 21 on all 6. Every w=1 family has >= 6 classes (forced: SORT(3,1) = 6).
- MILP "fn" (1531 weight vars, 3010 step families, 4375 base families): feasible, optimum = **all weights 1**,
  i.e. the plain count. No zero-weight class, so there is no rule to extract; feature rules are moot.
- The data never comes within 4 of the target step (min plain kill 12 stored, 15 generated). It cannot
  separate a good potential from a bad one. This is the whole reason for the verdict.

## Getting tight data (all failed within the cap)
- Window resynthesis of the 27-gate SORT(3,2) (`shrink.py`, other gates keep their truth tables):
  3-gate windows -> 2 gates: UNSAT on every one of ~170 windows (about 4 s each); 7- and 10-gate windows:
  single solves did not return in 25 min.
- Plain SAT for any 27-gate SORT(3,2) (`advsort.py 2 27 18`, no real constraint): no answer in ~10 min.
- SORT(3,2) at 22 gates with the first 6 fixed to an optimal SORT(3,1) on the top bits (`topfirst.py`): no
  answer in 30 min.

## Adversary
Since the fitted rule is the plain count, the adversary is: an r-gate SORT(3,2) circuit where BOTH top ties
kill <= 7 classes (encoding from `crazy/adv.py`). r = 27 and r = 30: no answer in 30 min each (no SAT, no UNSAT).

## Where it stops
It stops **earlier** than the shared-control obstacle: there is no near-optimal three-key circuit at w >= 2
(known window SORT(3,2) in [14, 27]), so every family available has 7+ classes of slack per top step.
Whether the weak end hits "a control computed once from all levels and reused by every level's selectors"
cannot be seen on this data; I did not reach it. The prerequisite is the same as idea 2: either a w=2 three-key
circuit near 14-20 gates, or the adversarial SAT above at r ~ 20-27 run for hours with a stronger set-up
(symmetry breaking under key permutations, cube split on the top-gate structure).
No Lean statement: no rule survived beyond the plain count, and the plain-count step 8 is the existing open target.
