# SORT(5,1) / SORT(6,1) search

Labels: "C++ search" / "SAT" only; nothing here is a proof. B2 gate count.

| size | method | status | nodes/time |
|---|---|---|---|
| n=4, 9 gates | C++ search (bfs.cpp) | complete, no chain | 4.2 s |
| n=5, 12..15 | C++ search (bfs.cpp) | incomplete | ~30x states/level (3, 32, 598, 17447 at depth 1-4); extrapolates to >1e9 states by depth 7 |
| n=5, s=13,14,15 | SAT (sat.py, cadical195, extra=2) | incomplete: timeout | 1800 s each, no answer |
| n=5, s=12 | SAT (same) | incomplete: killed by worker restart at ~35 min | no answer |
| n=5, total 15, prefix 2x sort2 / full adder fixed | SAT (pre.py) | incomplete: killed by restart at ~30 min | no answer |
| merge sorted 2-list + 3-list -> 5 thresholds, 4..8 gates | SAT (sat2.py) | UNSAT | 8 gates: 173 s; so this route needs >= 8+9 = 17 total (9 gates timed out, unknown) |
| insert 1 bit into sorted 4-list, 4..7 gates | SAT (sat2.py) | UNSAT | 7 gates: 3.7 s |

Best known (unchanged): n=5: 16, n=6: 22. Both re-verified by brute force (verify.py); identical to
origin/lead/machine-motif data/machine/circuits/sort_{5,6}_1.json. No improved circuit found.
SORT(5,1) remains in [12,16]; SORT(6,1) upper bound 22.
