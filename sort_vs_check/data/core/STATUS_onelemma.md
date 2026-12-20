
## top-six step tests (2026-12-20)

Scripts: `topsix/ev.py` (exact evaluator, truth tables as ints; N = distinct non-constant, non-literal classes up to complement, matching `N`/`Triv`/`norm` in Threshold.lean; wires 0..m-1 = a (index 0 MSB), m..2m-1 = b),
`known.py`, `known2.py` (kills on repo circuits), `sa.py` (annealing), `encode.py` + `adv_sat.py` (own SAT encoding), `lns.py` (SAT large-neighbourhood search).
Tie 1 is evaluated directly as the restriction a_top=b_top=1; this equals the Lean dual-family tie because `dual` is a bijection on inputs/outputs preserving class counts and triviality.
Sanity: every circuit below is verified to be a sorter on all 4^m inputs, N >= 4m and max kill >= 4 (`step4_split`) held everywhere.

### Kills on known circuits (tie0, tie1)
| circuit | m | gates | kills |
|---|---|---|---|
| experiments/sort2_msb.json | 2,3,4,5,6 | 9,17,25,33,41 | (6,6),(8,8),(8,8),(8,8),(8,8) |
| experiments/sort2_lsb.json | 2,3,4,5,6 | 11,18,25,32,39 | (7,7) at every m |
| twokey/newupper circ_2_m (best known) | 3,4,5,6 | 17,24,31,38 | (6,6) at every m |
No known circuit has either tie below 6 at m >= 3 (m = 2, 9 gates, msb: 6; width 2 is degenerate, 5 is reachable per STATUS_twokey6).

### Adversary: both ties kill <= 5
* Own SAT encoding (normalised gates, class-aware alive counting, kill <= 5 at both ties). Validated: with K = 6 the LNS recovers the 17-gate circuit (SAT, evaluator-verified sorter, kills (6,6)).
* Full (non-incremental) SAT, cadical153, 120 s: even plain 17-gate sorter synthesis (no kill constraint) does not finish, so **m = 3, r = 16..20 full solve: UNKNOWN**. No exact verdict.
* Annealing (2M iters x 4 runs, m = 3, r = 17 and 19, from the 17-gate sorter; m = 4, r = 24 and 26): best max-kill stays 6. No counterexample.
* SAT-LNS (free 5-8 random gates incl. their inputs and ops, everything else fixed; glucose4, 30000-conflict budget per call; neighbourhood UNSAT = no kill<=5 circuit in that neighbourhood; incomplete):
  | m | r | start | calls | neighbourhood UNSAT | budget-out | SAT |
  |---|---|---|---|---|---|---|
  | 3 | 17 | newupper | 741 | 552 | 189 | 0 |
  | 3 | 17 | msb | 1064 | 882 | 182 | 0 |
  | 3 | 18 | lsb | 922 | 723 | 199 | 0 |
  | 3 | 19 | newupper + 2 random gates | 713 | 532 | 181 | 0 |
  | 4 | 24 | newupper (2 seeds, window 5-7) | 341 / 306 | 300 / 265 | 41 / 41 | 0 |
  | 4 | 25 | msb | 1011 | 984 | 27 | 0 |
  | 4 | 26 | newupper + 2 random | 364 | 327 | 37 | 0 |
Verdict: **no counterexample to TwoKeyTopSixFrom1 at m = 3 or to TwoKeyTopSix at m = 4 found; nothing proved** (every r: UNKNOWN as an exact statement, heuristic evidence only: ~5000 solved neighbourhoods all UNSAT).
Padded circuits (r > min) are covered by `kill_mono`, so only the minimal / cone-only circuits matter; LNS with random extra gates found nothing either.
