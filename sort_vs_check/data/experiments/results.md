# Sort vs Check: small computational experiments

All code in this directory (`satenum.py` = copy of `../search/sat.py` refactored to expose the clause set, enumerate with blocking clauses, and add a joint `sortcheck` target; `e1.py`, `e1_net.py`, `e2.py`, `e3.py`). 1 core, every solver/enumeration run under `timeout 120`.

Conventions: wire functions are truth tables over all 2^(nw) inputs; gate classes are taken up to complement. "Sortedness" = CHECK function. "Comparison" = [key_i <= key_j] for either order i != j, or its complement (so also strict >). Gate sources for (c) include the inputs and all gates of the circuit; an extra gate = any of the 16 two-input functions of two available wires. In the (c) tables "3" means ">2 extra gates" (search stopped at 2).

## E1: minimum-size sorters, what do they contain?

Commands:
```
python3 e1.py 2 1 2 func 100000      # likewise: 3 1 6, 2 2 9   (output in e1_func.jsonl)
python3 e1.py 2 2 9 struct 100000 200 100   # structural blocking, 100 s enumeration (e1_struct22.jsonl, writes circs_2_2_9.json for E3)
python3 e1_net.py                    # (4,1): all 6^5 five-comparator networks (e1_net.jsonl)
```
"func" mode = blocking clause forbids the same ordered tuple of (normalised) gate truth tables, so enumeration is over distinct gate-function sequences. "struct" mode blocks the exact wiring/gate-op assignment. The SAT encoding is the one in sat.py (normal-form gates, symmetry breaking, every gate used), so "exhaustive" below means exhaustive for that encoding.

| case (n,w,s) | how obtained | exhaustive? | circuits enumerated | distinct gate-function SETS | (a) some gate = sortedness (or compl.) | (b) some gate = comparison (or compl.) | (c) extra gates to get sortedness: distribution over distinct sets | (d) distinct multisets of gate classes |
|---|---|---|---|---|---|---|---|---|
| (2,1,2) | SAT func | yes | 1 | 1 | 0/1 | 0/1 | {1:1} | 1 |
| (3,1,6) | SAT func | yes | 12 | 6 | 0/6 | 0/6 | {2:4, >2:2} | 6 |
| (2,2,9) | SAT func, 100 s | NO (sampled, time cap) | 20 | 7 | 0/7 | 0/7 | {1:1, 2:3, >2:3} | 7 |
| (2,2,9) | SAT struct, 100 s | NO (sampled, time cap) | 165 | 9 | 0/9 | 0/9 | {1:2, 2:4, >2:3} | 9 |
| (4,1,10) | all 5-comparator networks (AND/OR comparators, standard form) | exhaustive over comparator networks ONLY, not over all min circuits | 12 sorting networks | 3 | 0/3 | 0/3 | {>2:3} | 3 |

Notes: for (4,1) the SAT instance at s=10 did not finish within 50-60 s even with the extra symmetry clauses (extra=1,2), so no SAT enumeration was done; the (4,1) row only covers comparator-network sorters. The (2,2) SAT enumeration was slow (~5 s per solution), so the 7-9 distinct sets are a sample, not the full set. Distinct sets (dedup by set) are far fewer than circuits (165 structural -> 9 sets).

## E2: SORT and CHECK jointly (extra output = sortedness)

Commands (`bash run_e2.sh`, output e2.jsonl; each `python3 e2.py n w s extra`, `timeout 120`; extra=0 is the plain encoding, so UNSAT is a full proof):

| (n,w) | SORT | joint SORT+CHECK, s = SORT | s = SORT+1 | min joint size |
|---|---|---|---|---|
| (2,1) | 2 | UNSAT (s=2) | SAT (s=3) | 3 = SORT+1 |
| (3,1) | 6 | UNSAT (s=6) | SAT (s=7) | 7 = SORT+1 |
| (2,2) | 9 | UNSAT (s=9, 30 s; also UNSAT with extra=2 clauses, 21 s) | SAT (s=10) | 10 = SORT+1 |
| (4,1) | 10 | not run (plain SORT(4,1,10) already exceeds the cap with this encoding) | | |

The second E2 variant (restricted w+1-bit sorter used as a checker) was skipped, as allowed.

## E3: two keys, LSB restriction

Identity check (e3.py, exhaustive over all restricted inputs): in the sort function of 2 keys of w+1 bits, with LSB(key0)=0, LSB(key1)=1, the LSB of the MIN output key equals [upper(key0) > upper(key1)]. Verified for w=1 (4 points), w=2 (16), w=3 (64): holds in all.

Applied to the 165 structurally distinct minimum SORT(2,2) circuits (size 9, sampled, from E1 struct): inputs wire1:=0, wire3:=1; output = LSB of the min key (outputs[1]). For every circuit the restricted output wire is exactly [a>b] (asserted).

| quantity (out of 9 gates) | min | max |
|---|---|---|
| gates becoming trivial (constant or ± an input) | 1 | 4 |
| non-trivial gates duplicating an earlier gate up to complement | 1 | 4 |
| gates outside the fan-in cone of that output wire | 0 | 4 |
| removable (union of the three) | 5 | 7 |
| surviving gates (in cone, non-trivial, non-duplicate) | 2 | 4 |

(The minimum circuit for [a>b] on single bits has 1 gate; survivors are 2-4, so the restricted sorter is not literally a 1-gate comparator, but 5-7 of the 9 gates collapse.)

## Summary

1. In every enumerated minimum sorter (all cases; 0 of 1+6+7+9+3 distinct gate sets), no gate computes sortedness or a pairwise comparison, even up to complement; for w=1 the sorter is AND/OR comparator-style, which contains neither [x_i<=x_j] nor sortedness.
2. Getting sortedness from a minimum sorter's wires costs extra gates: 1 for n=2, 2 or more than 2 for n=3 and 4 (the 4-key comparator networks all need more than 2); so a sorter does not "contain" the check as an internal wire, and the gap to CHECK size (5 for n=4,w=1) is not small in this sense.
3. Joint SORT+CHECK has minimum size exactly SORT+1 in all three solved cases ((2,1): 3, (3,1): 7, (2,2): 10), proved by exhaustive SAT (UNSAT at SORT), so one extra gate suffices there even though no sorter wire equals the check.
4. The LSB identity (min-key LSB = [upper0 > upper1] under LSB restriction) is verified on the function for w=1..3, and in all 165 sampled min SORT(2,2) circuits 5-7 of 9 gates collapse (trivial/duplicate/outside cone), leaving 2-4 live gates for the 1-bit comparison.
5. Caveats: only (2,1), (3,1) E1 are exhaustive (for the encoding); (2,2) is a time-capped sample (165 circuits, 9 distinct function sets), (4,1) covers only comparator networks (12 networks, 3 sets).
