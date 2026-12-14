# CHECK(n,2) exact-size searches (B2 gates) — interim

Labels: "SAT" = sat.py/satcube.py (Knuth normal form, extra=2, cadical153); "C++ search" = enum6.cpp.

| Problem | Size | Status | Method | Time |
|---|---|---|---|---|
| CHECK(3,2) | 5 | UNSAT, complete | SAT; C++ search agrees | 0.13 s; 0.4 s |
| CHECK(3,2) | 6 | UNSAT, complete | SAT; C++ search agrees | 3 s; 66 s |
| CHECK(3,2) | 7 | UNSAT, complete | SAT | 64 s |
| CHECK(3,2) | 8 | INCOMPLETE (single run still going at time of commit) | SAT | - |
| CHECK(4,2) | 14 | INCOMPLETE (3 runs going) | SAT / fixsat presets | - |

No circuits found yet; CHECK(3,2) = 9 is not established until size 8 finishes UNSAT.
Raw outputs: n3_s{5,6,7}_e2.json. enum6.cpp: exhaustive chain search (too slow beyond size 6). satcube.py: sat.py plus env CUBE=j,k to fix first gate's input pair (cube-and-conquer).
