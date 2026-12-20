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

# R8 (M4-form check) and the M3 crossing — 2026-12-20

**Verdict: R8 is dead.** The only stored optimal sorter with w ≥ 2, SORT(2,2) = 9, combines bits on its data path.

**Which stored sorters are optimal.**
- (3,3), (3,4), (4,2) and (3,2) are stored as comparator-network constructions: 51, 72, 45 and 27 gates in `data/machine/circuits/`.
- Their known lower bounds are about 7w, so they are not optimal, and the rubric's step 1 cannot be run on optimal circuits at those cells.
- The exact optimal stored sorters are w = 1 (n = 2, 3, 4) and (2,2) = 9.

**Structural test** (`data/core/m4_form.py`; output in `m4_form_2_2.out`).
- For each wire, the test lists the bit positions j at which the wire always equals some input bit of position j. Call such a wire a "data wire at j".
- Every sorter output is trivially a data wire, so the test looks at how output gates are built.
- **w = 1.** Every gate is AND/OR of two data wires and is itself a data wire. AND(a,b) = "if a then b else a", so this is selection; it is consistent with M4.
- **(2,2) = 9, unique stored optimal.**
  - Output g12 = g5 XOR g11, where g5 = x1 XOR x3 (both low bits; not a data wire) and g11 is the selected low bit.
  - So g12 = x1 ⊕ x3 ⊕ g11, the parity trick "other = a ⊕ b ⊕ chosen". This is coding, not selection: three same-position data bits are XOR-combined.
  - This is the kill criterion "an optimal sorter that mixes bits".
- **The stored non-optimal network circuits** also swap by XOR (d = a⊕b, e = d∧s, a⊕e, b⊕e). They are semantically M3, but at gate level they mix bits the same way.
- **Not checked:** whether some other 9-gate (2,2) sorter is mix-free. One mixing optimal circuit is enough for the kill as R8 is phrased.

**Why R8 was weak anyway.** By `sliced_sort_route`, M4 = general B2 up to 9(3n−2)w gates, so "optimal sorters are M4" would add no counting power. The rung where counting works is M3.

**M3 crossing (managing session follow-up, OAI_SMALL §3.5/3.8).** Proved in `Restricted/Ladder.lean`:
- `two_pow_93_lt : 2^93 < 27!`.
- `m3_sep_27`: any selector DAG (any control) sorting 27 keys of 5 bits has 5L > (27−1)(4·5−3) + (27−2) = 467. Indeed L ≥ 94, so the data path is ≥ 470 bit selectors. The right side is the proved general-B2 checker bound `exists_checker_B2` at (27,5).
- **(27,5) is the smallest crossing.** No (n,w) with n ≤ 26, ⌈log₂ n⌉ ≤ w < 64 crosses (Python check). At n = 27 only w = 5 works, since 94w > 104w − 53 iff w ≤ 5.
- **Caveat:** the restricted bound counts bit selectors (≥ 1 gate each) and ignores control cost, so it compares a restricted-model sorter with a general-B2 checker.
- Build: `lake build` gives "Build completed successfully (5823 jobs)".
- `#print axioms SortVsCheck.Restricted.Ladder.m3_sep_27` = [propext, Classical.choice, Quot.sound].
- Sorries unchanged (Statements.lean ×3, Open.lean ×1).
