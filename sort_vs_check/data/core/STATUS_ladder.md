# STATUS: comparator-network ladder (k2 lead), 2026-12-15

Deliverables:
- `data/core/LADDER.md`: rungs M0–M5 plus M2′, each with its bound, numbers and reason.
- `SortVsCheck/Restricted/Ladder.lean`.

Build: `lake build` gives "Build completed successfully (5675 jobs)". Sorries are unchanged (Statements.lean ×3, Open.lean ×1). There is no sorry, axiom or native_decide in Ladder.lean.

`#print axioms` = [propext, Classical.choice, Quot.sound] for each of: `pnet_factorial_le`, `pnet_factorial_le_pow`, `ofComparator_step`, `m1_factorial_le`, `selnet_factorial_le`, `selnet_cost`, `m3_ratio_unbounded`, `slice_route`, `sliced_sort_route`.

Results:
- **M0–M2 (proved).** Permutation-choice networks satisfy n! ≤ ∏|opts|, whatever the control computes. Comparators are the case |opts| = 2, and k-position blocks the case |opts| ≤ k!. Shared adaptive control does not remove the log₂ n! decisions.
- **M3 (proved).** Indivisible keys with a selector DAG and any control give n! ≤ 2^L and data cost ≥ w⌈log₂ n!⌉. The ratio to the checker is unbounded.
- **M4 (proved construction; the count breaks).** A fixed network of 3n − 2 bit selectors routes any rearrangement of a bit slice with suitable control. So the sorter data path is (3n − 2)w selectors, and M4 equals general B2 up to O(nw).
- **M2′ (Koucký–Král).** It first fits on M4 as routing; as written it is M5.
- **M5 (open).** Stated as `M5GrowthOpen`.

Not formalized:
- the per-block gate cost on M2 (≥ w data gates per moving block), which is a modelling assumption;
- the B2 implementation of selectors (≤ 3 gates per bit mux).
