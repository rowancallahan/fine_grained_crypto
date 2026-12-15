# Layer-menu SAT adversary, n=3 w'=2 (and n=2 w'=3 calibration)

`adv_sat_n.py n w s B menu [timeout]` : generalisation of `../../twokey/adv_sat.py` (exactly s gates, normal form, pairwise distinct non-trivial classes,
every gate used, sorted outputs exact up to complement, kills <= B under every item; menu = none | Z (Z(j,c)) | all (Z + EQ(j))). Added: topological-order
symmetry breaking (a gate not using its predecessor must have colex-pair >= predecessor's). CaDiCaL cannot be interrupted from python, so a watchdog
process kills the run at the 120 s solver cap and prints `unknown`. `verify()` independently re-checks the sorter and the true kills of a SAT model.
`compose.py` builds an explicit (3,2) sorter from three copies of the 9-gate (2,2) sorter (CSE'd).

## Results (every solver call capped at 120 s)
Calibration (2,2), s=9: Z, B=5 UNSAT (35 s); all, B=5 UNSAT (39 s); all, B=6 SAT (1.4 s) -> reproduces min max-kill 6.

(3,2), 64-row tables, no kill constraint (sorter existence): s = 12,13,14,15,16,18,20,22,24,27 all **unknown** (timeout).
(3,2), s=27, Z-only B=17: unknown.  (2,3), s=19 sorter: unknown.
Explicit (3,2) sorter by composition: **27 gates** (N=27, all classes distinct), kills Z00 18, Z01 18, Z10 15, Z11 15, EQ0 18, EQ1 9
(max Z 18, max all 18; > 4(n-1)=8). `out/compose_3_2.json`.

So (3,2) is out of reach of plain SAT synthesis at 2 minutes: not even the sorter-existence question is decided for s<=27; the table s x B
has no SAT/UNSAT entries beyond the single constructive 27-gate point (kills 18, so B=18 SAT for s=27 at most, B<=17 unknown).
