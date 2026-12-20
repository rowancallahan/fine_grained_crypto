
## k2 lead, 2026-12-15: ChainAdditive in Lean, implications, number check

Lean: `SortVsCheck/CoreLemma.lean`, namespace `SortVsCheck.JobCosts`. There is no sorry, axiom or native_decide. CA is a named OPEN Prop; it is never assumed.

**(1) Definition.**
- `ChainAdditive R c`: for every circuit for job R at width w + 1 there is a circuit for R at width w that is at least c gates smaller. R is a property of circuits on k keys of width w with o(w) outputs, so it covers single outputs, pairs and sorters (3w outputs).
- `chain_bound`: CA plus a width-1 base b gives size ≥ b + c(w − 1).
- CA is stated for the JOB, not for a gadget. "CA for gadget g" means `ChainAdditive R_g C(g)`, where R_g is the unrolled chain.

**(2) Proved implications.** `#print axioms` = [propext, Classical.choice, Quot.sound] for all of these.
- `twoKeyCheckerTarget_of_CA : ChainAdditive CmpJob 4 → ∀ w, TwoKeyCheckerTarget w` (4w − 3). Base: `cmpLowerAt_four_one`.
- `twoCmpStrong_of_CA : ChainAdditive PairJob 8 → TwoCmpNoShareStrongOpen 0` (8w − 6). Base: `pair_one_ge_two` (new, proved): at w = 1 the outputs ¬a∨b and ¬b∨c are distinct and not inputs, so ≥ 2 gates.
- `strictSeparation_of_CA_sort : ChainAdditive SortJob 8 → ∀ w ≥ 1, StrictSeparation 3 w`. The sorter is ≥ 6 + 8(w−1) = 8w − 2 and the checker ≤ 8w − 5. This is circuit-level: it does NOT give the family-level `MuxLowerOpen`, whose measure is N rather than size, and no extra assumption is needed.
- `not_CA_check : ¬ ChainAdditive CheckJob 8`, proved from CHECK(3,1) ≥ 3 and CHECK(3,2) ≤ 9.
- No state-encoding assumption is needed in any implication, because CA is stated on the job.

**(3) Numbers.**
- C(MAJ(¬a,b,t)) = 4 exactly in B2: `data/core/gadget_cost.py`, sizes 1–3 UNSAT, 4 SAT. ✓
- Pair gadget (two majorities sharing b, free states t1, t2) = 8 exactly: size 7 UNSAT (`gadget_pair7.log`, 3000 s budget), 8 SAT. ✓
- "Three-key checker 8 per level" ✗: that is only the upper-bound slope; CHECK(3,2) ≤ 9 = 3 + 6.
- Per-level cost should be minimised over state encodings on both sides of the level, since a circuit may re-encode state at each cut. With a 1-bit state (comparison) this changes nothing. For the three-key sorter (about 13 tie and order states) it matters and is not computed.

**(4) Is CA as stated already refuted?**
- For the checker row: YES (`not_CA_check`). The checker is not a chain instance (its output is an AND of the state), and the TAG row built on it fails with it.
- Corrected TAG route: a 4-gate decoder on the 6 tag wires gives pair(w) ≤ SORT(3, w+2) + 4 (paper; not formalized). With CA(pair) this gives SORT(3,W) ≥ 8W − 26, below the checker's 8W − 5, so no separation.
- Not refuted:
  - comparison (1, 5, 9 consistent);
  - pair (2, 10 consistent);
  - sorter with c = 8: SORT(3,1) ≥ 6 and SORT(3,2) ≥ 14 = 6 + 8 are consistent.
- CA(sort, c) for larger c (e.g. 21) is not tested: the exact SORT(3,2) is unknown, somewhere in [14, 27].

CORE_LEMMA.md has been edited:
- the checker row is struck through and marked REFUTED;
- the TAG row is corrected;
- a "Corrections" paragraph was added.

Build: `lake build` gives "Build completed successfully (5681 jobs)". Sorries are unchanged (Statements ×3, Open ×1).
