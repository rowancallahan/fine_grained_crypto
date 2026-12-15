# Sorting vs checking: Boolean circuit bounds in Lean 4

Circuits over B2 (all 2-input gates), size = number of gates. Inputs: `n` keys of `w` bits.
Build: `lake build` (expect success with four `sorry` warnings, listed under "Open").

## Long-term goals (in order)

The end goal is a proved gap between sorting and checking that grows with the input, as groundwork
for a function that is cheap forward and provably expensive to reverse.

1. **Exists.** Sorter strictly larger than checker. Proved: 1-bit and 2-bit keys (all n), two keys (all widths). Cell (3,3) proved: `strictSeparation_three_three` (`Cell33Theta.lean`), via `widthStep_three_seven` (three keys: 7 gates per bit, sorter ≥ 7w−1 vs checker 8w−5; ties at (3,4), loses beyond). Open: n ≥ 3 with w ≥ 3 other than (3,3).
2. **Constant ratio above 1.** Proved only for 1-bit keys (ratio tends to 1.5).
3. **Grows with n.** Conditional: `Distinct.lean` proves an unbounded ratio for 2^w keys of 2w bits from the named external hypothesis `DistinctLowerBound` (source: openai/math `manyList_full`; copy in `../external_openai/`). Purely asymptotic: no numbers at practical sizes.
4. **Grows faster.** Not started.

Scope of goal 1: every number of keys and every key width, not selected cells.

Size allowance (not a target): a method that only works from some size on is acceptable if it starts by about 512 keys and 16-bit keys, i.e. theorems of the form "for all n ≥ n0, w ≥ w0" with n0 ≤ 512, w0 ≤ 16. Small cells are for exact data and proofs that reveal the general step.

## Spec (small; nothing else belongs here)

| File | Content |
|---|---|
| `SortVsCheck/Defs.lean` | `Sorts`, `ChecksSorted`, `key`, `val`, `B2`. Imports only CSLib and Mathlib. |
| `SortVsCheck/Statements.lean` | The six target statements (three are `sorry`). |
| `SortVsCheck/FineGrained.lean`, `AverageCase.lean` | One-way and average-case definitions (not used by the proofs below). |
| `SortVsCheck/Tests.lean` | Definitions tested on tiny circuits with `decide`. |

Planned: move these to `Spec/` and split the proofs out of `Statements.lean`.

## Proved (standard axioms only)

| Topic | Main theorems | Files |
|---|---|---|
| Checker upper bounds | `exists_checker_B2` ((n−1)(4w−3)+(n−2)); `exists_checker_B2_two` (5n−5 at w = 2) | `Checker`, `CheckerTwo` |
| Checker lower bounds | `checker_size_ge` (nw−1); exact at (n,1), n ≤ 4, and (2,2) | `CheckerLower`, `CheckerExact`, `Tiny/Check22`, `Tiny/Check41` |
| One-bit sorters | `one_bit_sorting_lower_bound_better` (3n−3) | `Threshold`, `Threshold52`, `OneBit`, `OneBitBetter` |
| Two-key sorters | `two_key_lower_bound_4w1` (4w−1); `widthStep_two_four` | `TwoKey`, `TwoKeyLift`, `TwoKeyWidth` |
| n-key sorters | `sorter_bound` (2nw+n−3); `sl_key_zero` (+2w per key) | `MultiBit`, `ManyKey`, `BlockZero`, `KeyZero` |
| Sorter upper bound | `exists_sorter_B2` | `Tiny/SorterUpper`, `Tiny/UpperCircuits`, `SmallCases` |
| Separation | `strictSeparation_one_two` (w = 1, 2, all n); `strictSeparation_two_key` (n = 2, all w) | `Margins`, `CheckerTwo` |
| Reductions | `checker_of_sorter`, `sorter_of_checker`, `checker_of_sorter_log` | `Reduction`, `CheckToSort`, `Relative` |
| Width lifting | `sortFamBound_add`, `sortFamBound_double`, `strictSeparation_add` | `Lift` |

## Conditional (hypothesis is a named open statement)

| Open statement | Gives | File |
|---|---|---|
| `WidthStep n c` with c ≥ 4(n−1) | separation for n keys at every width | `Lift` |
| `TwoKeyThinMaskedOpen` | two keys: 5w−3, margin w | `TwoKeyFive` |
| `SortFamBound 2 8 44` | separation at (3,8) | `KeyZeroSep` |
| `LowLevel n`, `CheckStep n` | separation for n keys, by reduction | `Relative` |
| `KeyStep w`, `MaskedTarget`, `LayerLoss` | see files | `Induction`, `CheckerExact`, `BlockZero` |
| a search returning true (too heavy for the kernel) | two keys: 4w, 4w+1 | `Tiny/Sort22b` |

## Open (`sorry`)

- `Statements.lean`: `sorting_lower_bound_target`, `sorting_lower_bound_target_wide`, `sorting_checking_constant_gap`.
- `Open.lean`: `strictSeparation_open` (n ≥ 3, w ≥ 3).

## Kept apart

| Folder / file | What | Status |
|---|---|---|
| `SortVsCheck/Restricted/` | Comparator-network model: sort vs check gap growing like log n | proved, restricted model |
| `SortVsCheck/Machine/` | Unrolled machine (infrastructure for the data tool) | proved, not used by the bounds |
| `SortVsCheck/Native/` | `native_decide` pathfinding | not imported, not proofs |
| `SortVsCheck/Feebly.lean` | A linear permutation with forward/inverse gap ratio → 2 | proved, parked |
| `data/` | Chart, solver and search data, literature reports | not proofs |
| `ATTEMPTS.md` | Attempts log, techniques, changed statements | |
