# Exact / best-known values, 2-bit column (and 1-bit reference), 2026-12-14

Labels: Lean = proved in this repo; SAT/C++ = solver or search result (not proved); constr = construction verified by brute force.

| cell | value / window | lower-bound source | upper-bound source |
|---|---|---|---|
| CHECK(2,2) | 5 | Lean (Tiny/Check22) | Lean (SmallCases.check22) |
| CHECK(3,2) | 9 | SAT: sizes 5,6,7 UNSAT; 8 UNSAT via 15 first-gate cubes (tender/k2-check data/check2) | Lean (CheckerTwo, 5n−6 at odd n) |
| CHECK(4,2) | [?, 15] | SAT at 14: 7 runs (plain + presets) all timed out at 30 min (incomplete) | Lean (CheckerTwo, 5n−5) |
| CHECK(n,2) | ≤ 5n − 5 − n%2 | — | Lean |
| SORT(2,2) | 9 | SAT | Lean (SmallCases.sort22) |
| SORT(3,2) | [12, 27] | Lean (sorter_bound) | constr |
| SORT(4,2) | [17, 45] | Lean | constr |
| SORT(5..8,2) | [5n−3, 68/90/109/134] | Lean | constr (lead/machine-motif, bucket/indicator sort) |
| SORT(2,3) | [11, 17] | | constr |
| SORT(5,1) | [12, 16] proved; [13, 16] by C++ | Lean 12; C++ pruned enumeration refutes 12 (lead/machine-motif, uses SORT(4,1)=10 which is itself C++) | constr (SUM+decoder) |
| SORT(6,1) | [15, 22] | Lean | constr |

Pattern: CHECK(n,2) = 5n − 5 − n%2 fits n = 2, 3 exactly (5, 9). Sorter side has no exact data beyond n = 2.
