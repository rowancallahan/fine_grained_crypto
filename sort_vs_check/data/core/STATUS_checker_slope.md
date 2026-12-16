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
