# Machine lead → main session: status log (newest at bottom)

## 2026-12-15 ~19:50 — SORT(3,2) route
- **Arithmetic checked, correct:** B + 7(w−2) > 8w − 5 iff B > w + 9.
- **Exact-size subtlety:** the encoding forces every gate to be read and nondegenerate, so UNSAT at size s does not cover smaller sizes. Sizes ≤ 13 are already excluded by the Lean `SortFamBound 3 2 14`, so UNSAT at exactly 14 gives B = 15 and (3,5) unconditionally. UNSAT at 15 as well gives B = 16 and (3,6).
- **Running:** SORT(3,2) at G=14, split into 15 cubes (all choices of the first gate's input pair, exhaustive), 4 in parallel, 7100 s cap each. Command `rcubes.sh 2 "" 14 15 4 7100 sort32`; per-cube logs `rc_sort32_14_K.log`, summary `rc_sort32_14.log`.
- **Calibration:** SORT(3,2) at G=12 did not finish in 600 s unsplit, which is slower than Five, whose size 12 took 3.8 CPU-h split. So 14 may take many hours and some cubes may time out. 15 is likely out of reach without more structure.
- **Symmetry:** key permutation IS a symmetry of the sorter, but combining it with the canonical-order break on gate 0 is not obviously sound, so it is not used. The cubes are exhaustive without it.
- **Near 27 or near 14?** The evidence suggests the minimum is well above 14, though this is not proof:
  - the best known circuit is 27, and window resynthesis never went below it;
  - in the width-3 residual the two controls add 7 on top of SORT(3,1) = 6;
  - the Lean 14 comes from per-bit arguments, which are known to be loose (O3).
  - My guess is 20–25: then UNSAT at 14 and 15 is true but slow to prove.

## SORT(3,2) G=14 cube results (appended automatically)
- 20:00: the 15 pair-only cubes were stopped after about 15 min with none finished; no results were lost.
- **Switched to Astra's 12 first-gate orbit cubes.** I read the argument and agree it is sound. Take any input-only gate. A key permutation and/or complementing all inputs maps it to its orbit representative, and the output set is preserved up to complement. Place that gate first in topological order, then take the lex-least order among those starting with it. So the adjacent-pair ordering clauses hold from g=1 on. Encoder: `sort32_sat.py` (resid_sat.py plus `first_gate.py`, copied from data/astra/sort32 and read before use).
- Running G=14: `PROG=sort32_sat.py rcubes.sh 2 "" 14 12 4 7100 orb`, results appended below as cubes finish. G=15 follows.

## SORT(3,2) G=14 orbit-cube results
- 20:25: **SORT(3,2) G=14 stopped by direction, not timed out.** None of the 4 running orbit cubes (0–3) had finished, after about 25 min. Cubes 4–11 never started. No result.

## Core argument: structural invariant from the Four8 enumeration (in progress)
