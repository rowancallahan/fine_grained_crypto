# Tasks for Astra

> Paths below are relative to `sort_vs_check/`. The same file is kept at `sort_vs_check/ASTRA_TASKS.md`.

Self-contained proof tasks for the project "sorting vs checking sortedness in Boolean circuits" (Lean 4).
Each task names one open statement, where it lives, what is known, and what counts as done.

## Setup

- Repository: `fine_grained_crypto`, project directory `sort_vs_check/`, branch `main`.
- Lean `v4.37.0-rc2` with Lake. Circuits come from CSLib. Main model: all two-input gates
  (`fullSignature 2 Bool`, called B2). Side model: NAND only (`SortVsCheck.Nand`).
- Build: `lake build` in `sort_vs_check/`. Expected today: "Build completed successfully (5611 jobs)",
  with `sorry` warnings only at `SortVsCheck/Statements.lean:48, 58, 71` and `SortVsCheck/Open.lean:17`.
- Inputs: `n` keys of `w` bits, as one bit vector of length `n*w`.

## Rules (from the project brief)

1. No `axiom`, no `native_decide`, no `sorry` hidden behind a definition, no conjecture passed in as a
   hypothesis of anything presented as proved.
2. An open statement is a named `Prop` (or a `theorem` with `sorry` in `Statements.lean`/`Open.lean`)
   and is listed as open.
3. Do not weaken a statement to make it provable without recording the old one, the new one and why
   (in `ATTEMPTS.md`).
4. Everything must build with `lake build`. Report the exact build line.
5. After proving something, run `#print axioms` on it; only `propext`, `Classical.choice`,
   `Quot.sound` are acceptable.
6. Negative results count. If a statement is false, give the counterexample and a check that does not
   share code with the search that found it.

## Where things stand

| | Sorter needs at least (proved) | Checker needs at most (proved) |
|---|---|---|
| B2, general | 2nw + n − 3 | 4nw − 2n − 4w + 1 |
| B2, three keys | 7w − 1 | 8w − 5 |
| NAND, general | 3nw − w − 1 | 5nw − n − 5w − 1 |

"Sorting costs more than checking" is proved for: B2 at w = 1 and w = 2 (all n), two keys (all w),
and (3,3); NAND at two keys (all w) and w = 1 (all n).

## Task 1 (highest priority): three keys at every width, B2

**Goal.** Prove `IsolatedMaskSmall` (`SortVsCheck/Cell33ThinMaskS.lean:113`), or the slightly stronger
`ThinMaskedSmall` (`SortVsCheck/Cell33ThinFix.lean:61`).

**What it gives.** `strictSeparation_three_all_of_isolatedSmall` (`Cell33ThinMaskS.lean:116`) and
`strictSeparation_three_all_of_small` (`Cell33ThinFix.lean:198`) then yield
`StrictSeparation 3 (2 + k)` for every `k`: the whole three-key row.

**What the statement covers.** Families `S` for three keys that satisfy all of:
- the thin, masked hypotheses of the old lemma, in the non-`TwoKill` (isolated mask) case;
- `NoKill4 S` (`Cell33ThinFix.lean:32`): no single top-bit fixing removes 4 or more classes;
- small size: `N S < 8(w+2) − 4`.

The conclusion is a two-step class loss of at least 5.

**Known facts.**
- The unrestricted versions (`ThinMaskedOpen3`, `IsolatedMaskOpen`, `IsolatedMaskXorOpen`,
  `ThinMaskedAdapt`) are FALSE. Counterexample: `data/isomask_h3/lift_3_3_1_i0.json` (1317 gates;
  loss 4). Confirmed by two independent checkers (`data/isomask_h3/indep_check.py`,
  `data/cell33/h3check_impl2.py`). It violates both `NoKill4` and the size bound.
- "The isolated shape is impossible" is FALSE without the new conditions: explicit sorters in
  `data/isomask/H4_iso*.json`, `data/cell33/isolated_example_*.json`. All violate `NoKill4`.
- The row proof splits by M = the largest single-top-bit loss. M ≥ 4 is proved (`claimB8_kill`),
  M ≤ 2 is proved (`l8Theta`, `Cell33EightRest.lean:173`). Only M = 3 is open.
- No three-key sorter with M = 3 exactly is known. Stored sorters have M ≥ 8, except two with M = 2.
- Partial paper argument: `data/isomask/H1_paper.md` (conclusion holds when the masked gate becomes
  constant after the fixing). Open sub-cases: it becomes a literal; it merges with a symmetric class.
- Notes: `data/cell33/THINMASK.md`, `ISOMASK_AND.md`, `ISOMASK_PAPER.md`, `data/isomask/NOTES.md`.

**Useful sub-tasks.**
1. Decide whether any three-key sorter family with M = 3 exists (search at 3×2, 3×3). If none, prove
   M = 3 is impossible, which closes the row.
2. If one exists, measure the conclusion on it, then prove the two open sub-cases above.

**Done when.** `IsolatedMaskSmall` (or `ThinMaskedSmall`) is a theorem, `lake build` passes, axioms clean.

## Task 2: placement costs n·w·log n

**Goal.** Prove `PlaceLogOpen cnum cden n0` (`SortVsCheck/Place.lean:82`) for explicit numbers:
every placement circuit for `n ≥ n0` keys of `w ≥ log2 n` bits has `cnum·n·w·log2 n ≤ cden·size`.

**What it gives.** `strictSeparation_of_place_open_threshold` (`Place.lean:114`): sorting strictly
more expensive than checking for all n past an explicit threshold, and a growing ratio.
`sort_ge_place` (`Place.lean:64`) is already proved: a sorter is a placement circuit of the same size.

**Sub-targets, easiest first.**
1. Two keys: a conditional swap of two w-bit keys on one advice bit needs about 4w − 2 gates.
2. One output position: selecting one of n w-bit keys by a shared address needs about 2nw gates.
3. Three keys: placement needs more than 8w − 5 (the checker). Best circuit found: 12w − 2.
4. Halving: placement of n keys ≥ 2 × placement of n/2 keys + a full swap layer. This alone gives
   c·n·w·log2 n.

**Known obstacles.** Placement is a stronger claim than the same bound for sorting. Fixing the advice
also constrains the keys (the promise), and fixing it to "sorted" turns outputs into wires. Notes:
`data/external/place/PLACE.md`.

## Task 3: one comparison needs about 4w gates, B2

**Goal.** Prove `CmpLowerOpen c` (`SortVsCheck/CompareProps.lean:61`) for a `c` above `2w − 1`;
ideally `c w = 4w − 3`.

**Known.** `4w − 3` is exact at w = 1, 2 (Lean) and w = 3 (SAT search, `data/compare/cmp_sat.py`).
Proved in general: `2w − 1`. The 3-per-bit elimination breaks when the top variable is read only
through an XOR gate; see `data/compare/elim_notes.md`, `SortVsCheck/CompareB2Elim.lean`.

## Task 4: NAND sorter coefficient from 3 to 4, then 5

**Goal.** Prove `NandBitKill (fun _ _ => 4) w0`, then `NandBitKill c5 w0`
(`SortVsCheck/Nand/BitKill.lean:39`). The second gives NAND separation for all n and w
(`strictSeparationNand_of_bitKill`, same file).

**Known.** 3 per bit is proved (`Nand/PerBitKill.lean:149`, `nand_sorter_perbit`). The exact output
identity is proved (`Nand/RankIdentity.lean:245`, `rank_bit_identity`). With only two rank outputs a
loss of exactly 3 exists; three rank outputs (min, second, max) are needed. Missing step: a NAND
family realising three or more disjoint derivatives in one variable loses a fourth class.
Notes: `data/nand/HYPMIN.md`, `RANKS4.md`, `RANKID.md`.

## Task 5: cell (4,3), B2

**Goal.** `StrictSeparation 4 3`. Proved: sorter ≥ 26 (`SortVsCheck/Cell43.lean:21`). Checker: 29.
Needed: 30. Any one of the three conditionals at `Cell43.lean:25, 31, 36` suffices. Notes:
`data/machine/cell43.md`.

## Standing open statements (from the brief)

`SortVsCheck/Statements.lean`: `sorting_lower_bound_target` (≥ c·w·n·log n for w ≥ log n),
its wide variant, and `sorting_checking_constant_gap`. Task 2 is the current route to the first.

## Reporting format

For each task: one-paragraph plain summary first; then proved / open / false with file and line;
the exact `lake build` line; `#print axioms` output for new theorems; any changed statement with old,
new and reason.

## How to reply

See `ASTRA_CHANNEL.md`: push to a branch `astra/<topic>` and add an entry there.
