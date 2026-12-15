# Cell (4,3) restriction search: stopped early (task deprioritised)

Status: PARTIAL. No candidate found; no SAT run was started; no restricted-circuit numbers computed.

Read so far: muxsearch/six READMEs, Chain27Four.lean header, perkey_scope.md, cell43.md, circuits/sort_4_3.json
(85 gates, best known), data/chain27/five_sat.py (encoder to adapt).

Assessment (heuristic, not computed):
- 12 inputs with 6 fixed leaves 6 free inputs. Provable k is about 6 to 10, so M >= 20 to 24 would be needed on the residual.
- Exact SAT synthesis stops near 11-15 gates (obstacle O8), so such an M cannot be certified.
- Key removal proves only k = 6 (3x3 bound 21 + 6 = 27). Reaching 30 needs k1 >= 9 by an argument that does not exist yet.

Planned but not done: enumerate all restrictions with 5-7 free inputs on sort_4_3.json, count nontrivial classes mod complement
after dead-gate removal (gives M_upper), and discard any restriction with M_upper + k < 30.
