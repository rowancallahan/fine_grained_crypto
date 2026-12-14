# SORT(5,1) / SORT(6,1) search (in progress)

| size | method | status | notes |
|---|---|---|---|
| n=4, 9 gates | C++ search (bfs.cpp) | complete, none | 4.2 s |
| n=5, 12..15 | C++ search (bfs.cpp) | incomplete | ~30x state growth/level (17k states at depth 4); infeasible |
| n=5, 12..15 | SAT (sat.py, cadical195) | running, 30 min cap | logs/ |
| n=5, 15 | SAT with fixed prefix (pre.py) | running | logs/ |
| 2+3 merge, 4..7 gates | SAT (sat2.py) | UNSAT | so merge-based n=5 needs >=17 total |

Best known: n=5: 16, n=6: 22 (re-verified by brute force; same as origin/lead/machine-motif data/machine).
