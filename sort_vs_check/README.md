# Sorting vs checking: Boolean circuit bounds in Lean 4

Circuits over B2 (all 2-input gates), size = number of gates. Inputs: `n` keys of `w` bits.
Build: `lake build` (expect success with four `sorry` warnings, listed under "Open").

## Long-term goals (in order)

The end goal is a proved gap between sorting and checking that grows with the input, as groundwork
for a function that is cheap forward and provably expensive to reverse.

1. **Exists.** Sorter strictly larger than checker. Proved (all gates): 1-bit and 2-bit keys (all n), two keys (all widths). Cell (3,3) proved: `strictSeparation_three_three` (`Cell33Theta.lean`), via `widthStep_three_seven` (three keys: 7 gates per bit, sorter ≥ 7w−1 vs checker 8w−5; ties at (3,4), loses beyond). Open: n ≥ 3 with w ≥ 3 other than (3,3).
2. **Constant ratio above 1.** Proved only for 1-bit keys (ratio tends to 1.5).
3. **Grows with n.** Proved, in the separate library `OAIExt` (not imported by the root): `sort_check_ratio_unbounded_proved` (`OAIExt/Discharge.lean:128`) — for every constant C', for all large enough w there is a checker K for 2^w keys of 2w bits with C'·|K| ≤ |S| for every sorter S. It discharges `DistinctLowerBound` (`distinctLowerBound_holds`, l.115) using the port of openai/math `manyList_full` in `OAI/` (Apache-2.0; changes in `OAI_PORT_CHANGES.md`). Axioms: propext, Classical.choice, Quot.sound. Limits: "eventually" only — no explicit threshold or exponent can be extracted (`data/external/openai_effective.md`); one input shape only. Build: `lake build OAIExt` → "Build completed successfully (7293 jobs)"; trimmed copy `lake build OAIExtMin` → "(7065 jobs)". Both need `allowNonModules = true` on the libs in `lakefile.toml` (without it lake accumulates a per-import warning and runs out of memory).
   Still wanted under goal 3: explicit constants and threshold for some growing ratio (any growing function of n; log n is one candidate, not required).
4. **Grows faster.** Make the ratio grow faster than in goal 3, including by constructing a custom function tailored to the proofs. Not started.

Scope of goal 1: every number of keys and every key width, not selected cells.

Size allowance (not a target): a method that only works from some size on is acceptable if it starts by about 512 keys and 16-bit keys, i.e. theorems of the form "for all n ≥ n0, w ≥ w0" with n0 ≤ 512, w0 ≤ 16. Small cells are for exact data and proofs that reveal the general step.

## Ladder status (two models)

Formulas multiplied out; n = keys, w = bits per key. Target range for new theorems: n ≥ 4, w ≥ 3, exact numbers.

| Step | All gates (main statement) | NAND-only (side model, `SortVsCheck/Nand/`) |
|---|---|---|
| 1 Separation | proved: w = 1, w = 2 (all n), n = 2 (all w), (3,3). Open elsewhere | proved: n = 2, all w (`Nand/TwoKeyNand.lean:539`). Open for n ≥ 3 |
| 2 Constant ratio | proved: w = 1 only (→ 1.5) | none |
| 3 Growing ratio | asymptotic, no numbers (`OAIExt/Discharge.lean:128`) | asymptotic, no numbers (`OAIExtMin/NandRatio.lean:20`) |
| 4 Faster | not started | not started |

Proved bounds, general n:

| | All gates | NAND |
|---|---|---|
| Sorter ≥ | 2nw + n − 3 | 2nw + n − 3 (`Nand/Lower.lean:23`) |
| Checker ≤ | 4nw − 2n − 4w + 1 | 5nw − n − 5w − 1 (`Nand/Checker.lean:133`) |
| Two keys: sorter ≥ / checker ≤ | 4w / 4w − 3 | 5w − 1 / 5w − 3 |
| Three keys: sorter ≥ / checker ≤ | 7w − 1 / 8w − 5 | 7w − 1 / 10w − 4 |

Separation and a constant ratio both follow once the sorter's proved nw coefficient exceeds the checker's (4, or 5 in NAND).

## Current work

| Owner | Task | Step |
|---|---|---|
| k2 lead | NAND two keys: step ≥ 6 per bit (ratio 6/5); generalise the peeling step to a bit column of n ≥ 4 keys; tagging lemma (sorter of w + log n bit keys outputs the sorting permutation) | 1, 2; 3 |
| k8 lead | NAND width step ≥ 5(n−1)+1 per column, n ≥ 4; adversarial test of `NandKeyStep6`; basis lifting layer (`Basis/`) | 1, 2 |
| machine lead | lower the checker (exact comparison minima, sharing across adjacent pairs, checker lower bound); NAND gate-loss data | 1, 2 |
| two-key lead | literature: short-key sorters (ratio ceiling), routing/superconcentrator constants, Russian school | 2, 3 |

Refuted or dead today (details in `ATTEMPTS.md`): `PhiLemmaK2 3` (Lean), `PhiLemmaK2W 3 2` (numeric; `PhiLemmaK2W 3 3` untested conjecture); three per-layer rank arguments; making the OpenAI proof explicit (`data/external/openai_backwards.md`); AND-count as a route to all-gates separation (parked, `AndPlusOneOpen`); all-gates two-key 5w (parked). No published lower bound for comparison exists beyond trivial (`data/literature_comparison.md` on lead/machine-motif).

Models: NAND sorter bounds ≥ all-gates sorter bounds (no loss); NAND size ≤ 5 × all-gates size (`Nand/Transfer.lean`, `Basis/Lift.lean`). A NAND separation or small ratio does not imply the all-gates one.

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
