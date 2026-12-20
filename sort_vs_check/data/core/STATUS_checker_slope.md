# STATUS: three-key checker slope (k2 lead) — PAUSED 2026-12-16

Where I stopped:
- **Mechanism of the w = 2 saving** (CheckerTwo.lean): the two lowest-bit corrections on the middle key can never both be 1, so one 4-term 1-bit sortedness check replaces two comparisons. A sketch says the trick does not scale per level: the corrections become ±1 increments of (w−1)-bit numbers. So the saving looks one-off, at the top level.
- **Top-level gadget** (top bits a′, b′, c′ plus the carries from below → checker bit; standard cost 9): sizes 4–6 UNSAT (`checker_top.log`). The size-7 run was STOPPED before finishing.
  - If size 7 is SAT, the checker is 8w − 7 for w ≥ 2: slope 8, a one-off saving of 2, matching CHECK(3,2) ≤ 9.
  - Against the proved sorter bound 7w − 1, that would give unconditional three-key separation for w ≤ 5. This is not yet established.
- **Middle-level pair gadget**, minimised over 2-bit state re-encodings (3 classes per side, mod negation/swap): the 6 of 9 encoding pairs done all need ≥ 8 (`checker_mid.log`). The search was stopped. So far, no evidence of a slope below 8.

Next step:
1. Rerun `python3 data/core/checker_gadgets.py top` at size 7 with a longer budget.
2. If SAT, prove the 8w − 7 checker in Lean (carry chains on the low w − 1 bits plus the 7-gate top gadget) and state the separation for w ≤ 5.
3. Finish the remaining 3 middle encoding pairs.

# RESULT 2026-12-20 — finished, negative

- **Top gadget**: sizes 4–8 are all UNSAT, so the exact cost is 9, which the standard construction achieves.
  - Size 7: `top_sat.py` "top G= 7 UNSAT 126.9s" and synth `checker_top7.log` "top size 7 None"; the two encoders agree.
  - Size 8: `top_sat.py` "top G= 8 UNSAT 9004.0s" (`top_sat_8.log`). It ran under a 12000 s timeout and finished well inside it.
  - Every smaller size was refuted without timeout, so the claim "no circuit of size 8" counts.
- **Middle pair gadget**: all 9 encoding pairs (3 classes per side) need ≥ 8 (`checker_mid.log`, `checker_mid2.log`). Re-encoding the state between levels does not help.
- **Consequence**: within the top/low decomposition (LSB-first carry chains plus the top gadget), there is no 8w − 7 or 8w − 6 checker.
  - The best checker stays 8w − 5 (`exists_checker_B2`) for w ≥ 3.
  - The w = 2 value 9 (`job3_upper_two`) is a one-off. It comes from the 1-bit low trick, which is outside this decomposition.
- **Separation**: no new unconditional three-key separation from the checker side. Steps 2 of the assignment (Lean proof of an 8w − 7 checker) is void.
- **Caveat**: these are exact results for this gadget decomposition only. They are not a lower bound on CHECK(3,w).
