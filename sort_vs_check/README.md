# Sorting vs checking: Boolean circuit bounds in Lean 4

Circuits over B2 (all 2-input gates), size = number of gates. Inputs: `n` keys of `w` bits.
Build: `lake build` (expect success with four `sorry` warnings, listed under "Open").

## Long-term goals (in order)

The end goal is a proved gap between sorting and checking that grows with the input, as groundwork
for a function that is cheap forward and provably expensive to reverse.

1. **Exists.** Sorter strictly larger than checker. Proved: 1-bit and 2-bit keys (all n), two keys (all widths). Cell (3,3) proved: `strictSeparation_three_three` (`Cell33Theta.lean`), via `widthStep_three_seven` (three keys: 7 gates per bit, sorter ≥ 7w−1 vs checker 8w−5; ties at (3,4), loses beyond). Open: n ≥ 3 with w ≥ 3 other than (3,3).
2. **Constant ratio above 1.** Proved only for 1-bit keys (ratio tends to 1.5).
3. **Grows with n.** Proved, in the separate library `OAIExt` (not imported by the root): `sort_check_ratio_unbounded_proved` (`OAIExt/Discharge.lean:128`) — for every constant C', for all large enough w there is a checker K for 2^w keys of 2w bits with C'·|K| ≤ |S| for every sorter S. It discharges `DistinctLowerBound` (`distinctLowerBound_holds`, l.115) using the port of openai/math `manyList_full` in `OAI/` (Apache-2.0; changes in `OAI_PORT_CHANGES.md`). Axioms: propext, Classical.choice, Quot.sound. Limits: "eventually" only — no explicit threshold or exponent can be extracted (`data/external/openai_effective.md`); one input shape only. Build: `lake build OAIExt` runs out of memory (lake itself) on a 15 GB machine; verified instead by compiling all 311 files with `lean -o` in dependency order (311/311 OK), independently by two sessions.
   Still wanted under goal 3: explicit constants and threshold for some growing ratio (any growing function of n; log n is one candidate, not required).
4. **Grows faster.** Make the ratio grow faster than in goal 3, including by constructing a custom function tailored to the proofs. Not started.

Scope of goal 1: every number of keys and every key width, not selected cells.

Size allowance (not a target): a method that only works from some size on is acceptable if it starts by about 512 keys and 16-bit keys, i.e. theorems of the form "for all n ≥ n0, w ≥ w0" with n0 ≤ 512, w0 ≤ 16. Small cells are for exact data and proofs that reveal the general step.

## Current work, by ladder step

Target form everywhere: a theorem for all n ≥ n0, w ≥ w0 with exact numbers. Tiny cells are test data only.

| Step | Model | Target statement | Owner | State |
|---|---|---|---|---|
| 1, 2 | all gates (main) | `PhiLemmaK2W 3 2` ⇒ separation n ≥ 4, w ≥ 2 and 9/8 for n ≥ 8, w ≥ 3 (`PhiWidth.lean`) | two-key lead | conjecture; `PhiLemmaK2 3` (w ≥ 1) refuted in Lean (`PhiK2Small.lean`) |
| 1 | all gates (main) | two keys ≥ 5w − K for w ≥ 3 | k2 lead | open; no counterexample in data |
| 1, 2 | AND-count (side; XOR/NOT free) | sorter AND-count > checker AND-count, all n, w; then ratio | two-key lead | sorter ≥ (n−1)w claimed, checker ≤ (n−1)w + (n−2): short by n−2 |
| 2, 3 | NAND-only (side) | NAND sorter ≥ (1+ε)·NAND checker for n ≥ n0, w ≥ w0; then growing | k8 lead (Lean), machine lead (data) | definitions and data in progress |
| 3 | all gates (main) | asymptotic only (`OAIExtMin`); explicit version not reachable from that proof (`data/external/openai_backwards.md`) | — | no work |
| 4 | — | — | — | not started |

Side models do not imply the main statement. AND-count bounds are also all-gates bounds (size ≥ AND-count) but the all-gates checker is about 4× larger. NAND and all-gates sizes differ by constant factors that can swallow a constant ratio.

## Induction structure (how the proofs are organised)

Everything is a statement about `SortFamBound n w B` ("every sorter of n keys of w bits has at least B gates", `KeyZero.lean:579`), built from a base case and two kinds of +1 step.

| Piece | Statement | Status | Where |
|---|---|---|---|
| Base | `SortFamBound 2 2 8` (kernel-checked) | proved | `TwoKeyBase8.lean:15` |
| Width step w → w+1 | `WidthStep n c`: one more bit costs ≥ c gates | definition | `Lift.lean:19` |
| | `WidthStep 2 4` | proved | `TwoKeyWidth.lean:33` |
| | `WidthStep 3 7` | proved | `Cell33Theta.lean:163` |
| | `WidthStep n (2n)`, n ≥ 2 | proved | `Cell33.lean:20` |
| | `WidthStep 2 5`, `WidthStep 3 8` | conditional on open Props | `TwoKeyAdaptive.lean:182`, `Cell33Eight.lean:356` |
| Key step n → n+1 | one more key costs ≥ 2w gates | proved | `KeyZero.lean:584` (`sortFamBound_succ`) |
| | `KeyStepStrong c`, `KeyStepLin a K w0 n0`: one more key costs ≥ c(w), ≥ a·w − K | open Props | `KeyStep.lean:19, 72` |
| Step ⇒ bound | iterate a width step / key step | proved | `Lift.lean:23`, `KeyStep.lean:22, 75` |
| Bound ⇒ separation | compare with the checker | proved | `KeyZeroSep.lean:36`, `Lift.lean:38` |
| Step ⇒ ratio | `KeyStepLin 5 8 16 3` ⇒ sorter ≥ 17/16 checker for n ≥ 12, w ≥ 16 | proved (conditional) | `KeyStep.lean:104` |

What each goal needs, in step form (checker costs 4(n−1) per bit and 4w−2 per key):

- Goal 1: width step ≥ 4(n−1), or key step ≥ 4w−2.
- Goal 2: key step ≥ a·w − K with a > 4 (ratio a/4).
- Goals 3–4: a key step that grows with n, e.g. a·w·log₂ n − K, which sums to about a·n·w·log₂ n and gives ratio (a/4)·log₂ n minus lower-order terms. Not yet stated in Lean.

Longer-term use: the lemmas behind each proved step (readers die, contraction, forced outputs, masking dichotomy) are the toolkit; the plan is to later design a function on which these same tools give a faster-growing gap.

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
| `LongKeySortBound κnum κden n0` (open; κ = 2, n0 = 4 consistent with known circuits) | ratio ≥ κ log₂ n / 4 for w ≥ log₂ n (B2; NAND with 5) | `LongKey` |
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
