# CHECK(n,2) exact-size searches (B2 gates, size = gate count)

Labels: "SAT" = sat.py / satcube.py (Knuth normal form, extra=2 i.e. every-input-read + Knuth rewiring clause, cadical153);
"C++ search" = enum6.cpp (exhaustive chain search). Exact-size-s runs require every gate used and non-degenerate;
a circuit of size < s is covered by the smaller-size runs.

## CHECK(3,2)
| Size | Status | Method | Time |
|---|---|---|---|
| 5 | UNSAT, complete | SAT; C++ search agrees | 0.13 s; 0.4 s |
| 6 | UNSAT, complete | SAT; C++ search agrees | 3 s; 66 s |
| 7 | UNSAT, complete | SAT | 64 s |
| 8 | UNSAT, complete | SAT, 15 cubes (first gate reads inputs j<k<6 for all 15 pairs), each UNSAT (cubes/c_*.json, 7-193 s each, 1050 s total, 4 parallel). The single uncubed run did NOT finish in 30 min. | see cubes/ |
| 9 | SAT: circuit found, brute-force verified (n3_s9.json, `python3 verify.py n3_s9.json`) | fixsat.py preset tx (t1,t2,h2^t1,h2^t2) + 5 SAT gates | seconds |

Conclusion (SAT, relies on the Knuth rewiring clause being WLOG and on encoding correctness): CHECK(3,2) = 9.

## CHECK(4,2)
Upper bound 15 from construction (not re-derived here). Searches for 14, each capped at 30 min:
| Run | Status |
|---|---|
| plain SAT size 14 (sat.py check 4 2 14, extra 2) | timeout, incomplete |
| fixsat preset t (3 fixed gates) + 11 | timeout, incomplete |
| fixsat preset ty + 8 (total 14) | timeout, incomplete |
| fixsat preset tx (7 fixed) + 7 (total 14) | timeout, incomplete |
| fixsat preset tz (6 fixed) + 8 (total 14) | timeout, incomplete |
| fixsat preset tx + 8 (total 15), sanity check | timeout at 30 min (even the known bound not reproduced) |
| fixsat preset tx + 9 (total 16) | SAT (n4/tx_G9_total16.txt; not a useful bound) |

No size-14 circuit found and no CHECK(4,2) lower bound completed: CHECK(4,2) in [?, 15], status incomplete.
