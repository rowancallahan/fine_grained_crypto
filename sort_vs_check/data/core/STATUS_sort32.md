# SORT(3,2) from above: best found 25 (was 27)

**Verdict: SORT(3,2) <= 25.** Known window now [14, 25]. Nothing <= 22 found, so no weighted-MILP rerun (item 3 not triggered).
The searches are uncertified heuristics. The circuit itself is checked exhaustively.

## The circuit
- `data/machine/circuits/sort_3_2_25.json` (repo json convention: inputs key-major MSB first, gate tt index 2a+b, outputs key-major).
- Verified on all 64 inputs by two independent evaluators: `sort32/wres.py check` and `weighted/jsonconv.py`
  (the brute-force convention checker that also accepts every repo sorter json).
- 25 gates, 25 distinct non-trivial classes.
- Top-tie kill (a0=b0=c0 := 0 / 1): 17 / 17.
- Bottom-tie kill (a1=b1=c1 := 0 / 1): 16 / 16.
- Whole-key comparisons ([ki<kj] or [ki<=kj], any pair, up to complement) as gates: **none**.
  The same holds for the old 27-gate circuit and for all four 26-gate circuits found.
  So no gate is a whole-key comparison reused by both levels. Control information is spread over partial signals.

| circuit | gates | top kill | bottom kill | whole-key cmp |
|---|---|---|---|---|
| machine/circuits/sort_3_2.json | 27 | 18,18 | 15,15 | none |
| sort32/wres_1_26 | 26 | 18,18 | 14,14 | none |
| sort32/wres_4_26 | 26 | 15,15 | 20,20 | none |
| sort32/wres_7_26 | 26 | 18,17 | 15,15 | none |
| sort32/wres_41_26 | 26 | 17,18 | 15,15 | none |
| **sort_3_2_25** | **25** | 17,17 | 16,16 | none |

Even at 25 gates, the top step kills 17, far above 8. The weak end stays loose.

## Per-approach outcomes
(a) **Top level fixed to an optimal SORT(3,1), solver fills the rest** (`weighted/topfirst.py`, lib.synth with the first 6 gate tables fixed):
- r = 22: TIMEOUT at 30 min.
- r = 24: stopped after about 15 min, no answer.
- r = 26: no answer in about 40 min; stopped once 25 was found by (c).

(b) **Rank-based** (`sort32/rank.py`): the 3 whole-key comparisons [a<=b], [b<=c], [a<=c] are given as free inputs; minimum gates for the 6 outputs on all 64 rows:
- <= 8 UNSAT (7 s); <= 9 UNSAT (233 s); <= 10 TIMEOUT (900 s).
- So this form costs >= 10 (selection) + >= 10 (two LE_2 comparisons alone are 10 exact, OVERLAP.md) = >= 20 in total.
- That does not beat 25 unless the selection is about 10 and the three comparisons share heavily. Not pursued further.

(c) **Window resynthesis** (`sort32/wres.py`). A random connected window of 4..9 gates (also 8..12 in `wresbig`), with <= 4..8 leaves, is replaced by a minimum exact circuit (pysat Glucose4 with a conflict budget). Three relaxations of what the window must compute:
- (i) required only on leaf patterns that occur (satisfiability don't-cares);
- (ii) with probability 0.3, per-node observability don't-cares;
- (iii) with probability 0.5, the full Boolean relation: any window-output tuple that keeps all 6 sorter outputs correct on that row.

Every accepted move is re-verified on all 64 rows. Equal-size moves are accepted half the time.

Runs:
- 27 -> 26 in 165 s (care sets only).
- Composed 29-gate start -> 26 in about 2 min.
- 26 -> 25 after about 950 s with (ii) and (iii) (run seed 8).
- Then 25 held for about 45 min in each of 3 runs (13000 to 19000 window steps).
- Large windows (8..12 gates): no gain in about 12 min.
- A fresh start from another composed seed went 29 -> 26 and stalled.

Symmetry breaking under key permutations and a cube split on the top-gate structure were not added. The window instances are small enough that they were not the bottleneck. A whole-circuit SAT at 24 would need them.

## Where it stops
- 25 is a local minimum for windows of <= 9 gates with full relation flexibility.
- Next: whole-circuit SAT at 24 with key-permutation symmetry breaking, seeded by fixing the top-level part of the 25-gate circuit; or windows of 10..14 gates with longer budgets.
- The structural answer to the question asked: no small circuit found so far uses a whole-key comparison at all, reused or not.
