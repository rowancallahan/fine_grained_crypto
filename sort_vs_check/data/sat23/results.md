# SAT-checked B2 sizes, SORT(2,3) and parts (SAT-checked, not a Lean proof)

enc.py = copy of data/search/sat.py (extra=2 symmetry breaking; kinds sort/min/max; no swap symmetry). run.py = runner, 120s cap incl. Python clause generation; SAT circuits are verified on all inputs.

Validation (run.py, cadical153): SORT(2,2) s=9 SAT 1.7s, s=8 UNSAT 9.7s. SORT(2,3) s=16/17 did NOT come back SAT within 120s.

| kind | w=3, s | solver | result | time (s) |
|---|---|---|---|---|
| max | 5 | cadical153 | UNSAT | 0.1 |
| max | 6 | cadical153 | UNSAT | 0.3 |
| max | 7 | cadical153 | UNSAT | 3.8 |
| max | 8 | cadical153 | UNSAT | 46.2 |
| max | 9 | cadical153 | unknown | 120.0 |
| max | 10 | cadical153 | unknown | 120.0 |
| min | 5 | cadical153 | UNSAT | 0.1 |
| min | 6 | cadical153 | UNSAT | 0.8 |
| min | 7 | cadical153 | UNSAT | 7.4 |
| min | 8 | cadical153 | UNSAT | 81.2 |
| min | 9 | cadical153 | unknown | 120.0 |
| min | 10 | cadical153 | unknown | 120.0 |
| sort | 11 | cadical153 | unknown | 120.0 |
| sort | 11 | glucose4 | unknown | 120.0 |
| sort | 11 | maplechrono | unknown | 120.0 |
| sort | 12 | cadical153 | unknown | 120.0 |
| sort | 12 | glucose4 | unknown | 120.0 |
| sort | 12 | maplechrono | unknown | 120.0 |
| sort | 13 | cadical153 | unknown | 120.0 |
| sort | 14 | cadical153 | unknown | 120.0 |
| sort | 15 | cadical153 | unknown | 120.0 |
| sort | 16 | cadical153 | unknown | 120.0 |
| sort | 17 | cadical153 | unknown | 120.0 |

No SAT circuit found for any case. Min-only and max-only need >= 9 gates (s<=8 UNSAT). SORT(2,3): all s=11..17 unknown at 120s.
