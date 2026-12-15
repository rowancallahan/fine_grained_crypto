# NAND width step: anatomy of the column cascade (data only)

Scripts (all exhaustive truth tables, N = n*w <= 12, every circuit re-verified as a sorter):
`cascade.py` (per-circuit classification, col:=0 and col:=1, out: `cascade_out.txt`), `cascade2.py` (cause breakdown and
column-only members by support size, `cascade2_out.txt`), `cascade3.py` (structural vs semantic constants, `cascade3_out.txt`),
`cascade4.py` (provable 2-level kill count).  Circuits: width/init, width/out, results.jsonl (all optimal (n,w) <= (2,2),
(3,1)), keystep_adv.  Members = distinct non-atom functions (atom = constant or positive literal).
Restriction = MSB column := 0^n (= TwoKeyNand `nf_step` top layer for n=2); col := 1^n gives the same drops up to 1-2.

## 1. Classification of what dies under MSB-column := 0 (drop = M - M', n = 3..5, w = 2,3)
Categories (a) column-only non-atom members (constant after restriction, includes negated column literals);
(b) collapse to a surviving literal: positive x_j (dies) / negated (survives as a member, may merge);
(c) other constants: direct readers of a column input (NAND(0,.)=1), forward-propagated structural constants
(NAND(1,1)=0, NAND(0,.)=1), purely semantic constants (reconvergence); (d) merges (two members restrict to one function).

| circuit family | (n,w) | M | (a) col-only | direct readers | forward cascade | semantic-only | lit collapse | merges | drop |
|---|---|---|---|---|---|---|---|---|---|
| netrip (B2 net, ripple cells) | (3,2) | 51 | 6 | 8 | 7 | 3 | 0 | 10 | 34 |
| netrip | (4,2) | 85 | 10 | 10 | 15 | 5 | 0 | 16 | 56 |
| netrip | (5,2) | 153 | 18 | 12 | 33 | 9 | 0 | 29 | 101 |
| net13 annealed (min drop) | (3,2) | 35 | 8 | 5 | 1 | 2 | 2 | 3 | 21 |
| net13 annealed | (4,2) | 62 | 27 | 0 | 0 | 5 | 2 | 5 | 39 |
| net13 annealed | (5,2) | 107 | 43 | 0 | 1 | 9 | 3 | 12 | 68 |
| layermenu / machine | (3,2),(4,2) | 56..124 | 26..44 | 0 | 0 | 3..5 | 0 | 1..36 | 30..85 |
| optimal (2,2), 40 circuits | (2,2) | 13 | 3..6 | - | - | - | 0-1 | 0 | 7..8 |
| optimal w=1 (n=3) | (3,1) | 11 | 11 | | | | | | 11 |
Full per-circuit lines: cascade_out.txt, cascade2_out.txt, cascade3_out.txt.  Minimal observed drop: 21 (3,2), 39 (4,2), 50 (4,3), 68 (5,2)
versus 5(n-1)+1 = 11, 16, 16, 21: about 2-3x the needed margin, all drops quadratic-looking (21, 39, 68), but none proved.
Neg-literal collapses (b, negated) are few (0-8) and mostly survive; positive-literal collapses 0-5.

Structure: two regimes.  (i) "Column-heavy" circuits (layermenu, machine, annealed net13): the column logic is computed
by many pure-column members (27-49 of M), no direct reader exists other than column-only members, cascade ~0.
(ii) "Mixed" circuits (netrip, keystep_adv): few column-only members (6, 10, 18) but ~2n direct readers per column
and a long forward cascade (7, 15, 33) plus ~10-30 merges.  The cascade is exactly forward constant propagation
from readers (NAND(0,v)=1, then NAND(1,1)=0 ...) plus reconvergence constants; backward forcing (inputs of const-0 gates) adds <= 4.

## 2. Key question: minimum number of non-atom column-only members
The conjecture "every sorter contains >= sort_NAND(n,1) (11 for n=3, >=14 for n=4) column-only members" is FALSE on data:
netrip has column-only counts 6 (3,2), 6 (3,3), 10 (4,2), 10 (4,3), 18 (5,2) < 11, 14, 21.  Reason: the top outputs
T_k are column-only functions, but a multi-bit comparator/swap cell computes them from MIXED intermediate members
(e.g. mux(c, a0, b0) with c depending on all bits), so the 1-bit NAND sorter is never a sub-circuit of the sorter.
The trivial bound is n (outputs T_1..T_n are distinct non-atoms for n >= 2); the netrip counts n=3,4,5 are 6,10,18 (= 2n, 2n+2, 3n+3),
so the true minimum of column-only members is at most these and no proof of anything near 5(n-1) exists via this route
(5(n-1)+1 = 11, 16, 21 exceed 6, 10, 18 for all three n).  Column-only alone cannot give the width step.

Provable 2-level cascade (cascade4.py, essentially nandWidthStep_succ): T_k restricts to 0, so both inputs u,v of its gate
restrict to 1; u(0^n)=v(0^n)=1 whereas T_j(0^n)=0, hence u,v are never among the T_j.  Counted on data: outputs + distinct
non-atom inputs of the n top-output gates = 5 (n=2), 7..9 (n=3), 10..12 (n=4), 10..15 (n=5); i.e. min = 2n and
attained.  Lower bound is therefore ~2n (plus sharing), far below 5(n-1)+1; the cascade below the top two levels is not
forced by any argument found (the bit-1 outputs do not die; their NAND inputs only satisfy a disjunction p AND q = 0).

## 3. Status
No statement of the form "n*w-bit NAND sorter family contains >= g(n) functions dying under column := 0 with g(n) > 5(n-1)"
is supported as a *structural* column-only count (refuted for the column-only version, n=3,4,5).  Open Prop (data-supported, unproved):
`NandWidthStep n c` with c ~ 2n^2 empirically (min measured drops 21, 39, 68 at n = 3, 4, 5; w=2) where the dying members are
column-only OR cascade OR merged.  A proof must account for the cascade (members constant on the subcube col = 0 that read no column variable
directly) -- e.g. by counting distinct functions constant on the subcube, which is a semantic quantity (cascade3 'sem' + 'fw').
Not attempted in Lean (no clean lemma emerged; no new Lean added).  SAT optimal (3,2) sorter still out of reach: lower bound 14 (UNSAT at 114.7 s),
15+ time out at 120 s (results.jsonl), so no optimal (3,2)/(4,2)/(3,3) circuits were available to analyse; optimal data are (2,2) (40 circuits) and w=1.
