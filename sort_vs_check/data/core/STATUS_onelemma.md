# What follows from the single assumed lemma `twoKey_six`

`twoKey_six (m) (hm : 4 ≤ m) : SortFamBound 2 m (6*m - 2)` (TheLemma.lean, `sorry`).
All results are in `SortVsCheck/FromTheLemma.lean`. The `_of_` theorems take it as an explicit
argument `H2`; `#print axioms` on them shows only `propext, Classical.choice, Quot.sound`
(no `sorryAx`), so no other sorry is involved. Corollaries with `H2 := twoKey_six` show `sorryAx`
only through it.
Build: `lake build SortVsCheck.FromTheLemma` (succeeds).

## (a) Comparison bound for LE_w: NOT useful, not derivable
- A two-key sorter is a comparison plus 4 gates per bit (`x_i = a_i xor b_i`, `d_i = x_i and c`,
  `min_i = a_i xor d_i`, `max_i = x_i xor min_i`). So `CMP(m) >= 6m - 2 - 4m = 2m - 2`.
  Weaker than the proved `3m - 2` (`cmp_size_ge_three`). Confirmed (arithmetic; not formalised,
  the circuit-level reduction is not in Lean and would give nothing).
- `restrict_embL` (sorter_{m+1} -> sorter_m + LE_m, then `kill_embL_two`): gives
  `CombBound m G` with `G >= 6(m+1) - 2 - 2 = 6m + 2` for the pair (sorter_m, LE_m); removing the
  sorter costs 4m, so `LE_m >= 2m + 2`. Same slope 2. Wrong direction as expected.
- To reach `4m - 3` this route needs the combined family (sorter_m together with LE_m) to have
  `>= 8m - 3` classes; that equals the upper bound `(4m-3) + 4m` for the combined family, i.e. slope 8.
  Not reachable from slope 6.
- Covering lemma: exactly the existing open `TwoKeyCheckerTarget`/`CmpLowerOpen (fun w => 4*w-3)`;
  no sorter-based lemma helps. In Lean:
  `theorem cmp_four (w : ℕ) (hw : 1 ≤ w) (C : Circuit (fullSignature 2 Bool) (2*w) 1) (hC : ComputesLE w C) : 4*w - 3 ≤ C.size`.

## (b) General n
Iteration (`sortFamBound_of_twoKey_six_of`): `SortFamBound n w (6w - 2 + 2w(n-2))` for `n >= 2, w >= 4`.
Checker: `(n-1)(4w-3) + (n-2)` (`strictSeparation_of_sortFamBound` needs `checker < B`).
`iter_margin_iff` (proved): iterated bound beats checker iff `n <= 3`. (Condition: `2n(w-1) < 6w-3`.)
So **only n = 3** (n = 2 already known), all `w >= 4`: `strictSeparation_three_direct_of`
(3 keys: `8w - 2` vs `8w - 5`). Remark: this is a direct two-line derivation of the three-key case
(`strictSeparation_three_of_two` in KeyZeroSep.lean already does it); the O2At mux machinery is not
needed when `twoKey_six` is assumed (it yields only `8W - 4`, weaker than `8W - 2`).

O2At's argument does NOT generalise: the width step `SortFamBound 3 (w+1) B -> SortFamBound 3 (w+2) (B+8)`
rests on `twoTopZeroW`, the 3-key `Peel`/`l8Theta` small-case lemmas (Cell33*) and the 3-key base
`sortFamBound_three_seven_mul`. An n-key version needs a width slope `> 4n-4` (12 for n = 4) with n-key
peel lemmas that do not exist.

**Proposed single statement** (`KeyStepFour`):
```lean
def KeyStepFour : Prop :=
  ∀ n w B : ℕ, 3 ≤ n → 3 ≤ w → SortFamBound n w B → SortFamBound (n + 1) w (B + 4 * w - 2)
```
`4w - 2` is the checker's per-key slope. Base `SortFamBound 3 w (8w-4)` for all `w >= 3` comes from
`twoKey_six` (w >= 4) and `sortFamBound_three_seven_mul` (w = 3) (`sortFamBound_three_base_of`);
then `(4w-2)(n-1) = checker + 1`. Proved:
`strictSeparation_open_of_keyStep (H2) (HK : KeyStepFour) : ∀ n w, 3 ≤ n → 3 ≤ w → StrictSeparation n w`
(`...keyStep'` instantiates `H2 := twoKey_six`).

## Single replacement lemma (covers twoKey_six and KeyStepFour's consequence)
```lean
def NKeySlope : Prop :=
  ∀ n w : ℕ, 2 ≤ n → 3 ≤ w → (4 ≤ w ∨ 3 ≤ n) → SortFamBound n w (6 * w - 2 + 4 * w * (n - 2))
```
Proved: `twoKey_six_of_nKeySlope` (n = 2) and `strictSeparation_open_of_nKeySlope`
(all `n >= 3, w >= 3`; no `twoKey_six` needed separately). Slope `4w` per key is the minimum the
checker forces; the proved key-zero step gives only `2w`.

## (c) Statements / Open
| target | status |
|---|---|
| `strictSeparation_three_all` (n=3, all w) | derived from `twoKey_six` (existing, and `strictSeparation_three_direct_of` for w >= 4) |
| `strictSeparation_open` (n >= 3, w >= 3) | NOT derivable from `twoKey_six` alone (n >= 4 fails: iterated slope 2w per key < checker slope 4w-2). Derived from `twoKey_six` + `KeyStepFour` (`strictSeparation_open_of_keyStep`), or from `NKeySlope` |
| `strictSeparation_all` | follows from `strictSeparation_open` (Open.lean), so same status |
| `sorting_checking_constant_gap` | NOT derivable: needs sorter slope strictly above the checker's ~4 per key-bit, for all `w >= 1` (including w = 1, where the proved bound is 3n-4); `NKeySlope` (slope 4) is also not enough. Conditional reduction proved: `constGap_of_slope` from `∀ n w, 22 ≤ n → 1 ≤ w → SortFamBound n w ((9*n*w+1)/2)` |
| `sorting_lower_bound_target`, `_wide` | NOT derivable: superlinear (`n w log n`); any lemma of the form `SortFamBound n w (c*n*w + ...)` is linear in `n w`. Would need `SortFamBound n w (n*w*Nat.log2 n / c)` with unbounded growth, a superlinear circuit lower bound |

## Caveats
- `KeyStepFour` / `NKeySlope` are unproved proposals; truth is plausible (real sorters cost far more per key)
  but there is no evidence beyond that.
- `NKeySlope` for `n >= 3, w = 3` asserts (e.g. n = 3) `SortFamBound 3 3 28`, above the proved 21.

## Lead verification and addition (2026-12-20)
- Merged into `lead/two-key`. I renamed the helper's `KeyStep` to `KeyStepFour` because the name clashed with `Induction.KeyStep` and broke the root build. Full `lake build` → "Build completed successfully (5835 jobs)."
- `#print axioms`: every `_of` theorem (explicit hypotheses) gives [propext, Classical.choice, Quot.sound]. Only `strictSeparation_open_of_keyStepFour'` and the `twoKey_six` instances show `sorryAx`, which comes from `twoKey_six`.
- **Weaker single lemma suffices for n = 3:** `strictSeparation_three_of_sixMinusFour` (axioms: propext, Classical.choice, Quot.sound) proves that `∀ m ≥ 4, SortFamBound 2 m (6*m − 4)` gives `StrictSeparation 3 w` for w ≥ 4, in one key step (8w − 4 > 8w − 5). `sixMinusFour_of_twoKey_six` shows it is implied by `twoKey_six`. So the assumed lemma can be lowered by 2, to `theorem twoKey_six' (m) (hm : 4 ≤ m) : SortFamBound 2 m (6*m − 4)`. Widths w ≤ 3 are covered by the existing proved cells (`strictSeparation_three_le_four`). The O2At mux machinery is not needed for this.
- **Caution on `NKeySlope`:** at w = 3, n = 3 it asserts 28 classes against the proved 21 and the checker's 19. Its truth there is untested. `KeyStepFour` together with the 6m − 4 lemma is the more conservative pair.

## Piece C and weaker premises (2026-12-20, lead)
Piece C asked for N(T) ≥ L + 2m + 1 in the O2At residual, so that 6m − 3 would suffice. It is superseded: three-key separation needs only 6m − 4 for two keys, by the direct key step (`strictSeparation_three_of_sixMinusFour`), so the O2At residual is not needed. I did not attempt piece C. New file `SortVsCheck/SeedFree.lean`, in the root import:
- `strictSeparation_three_of_seed14 : TwoKeyTopSix → SortFamBound 2 3 14 → StrictSeparation 3 W` for every W ≥ 1. The seed drops from 16 to 14; the proved value is 12.
- `TwoKeyTopSixFrom1` is `TwoKeyTopSix` with `1 ≤ w` instead of `2 ≤ w`, so the step also runs from width 2 to width 3.
- `strictSeparation_three_of_from1 : TwoKeyTopSixFrom1 → StrictSeparation 3 W` for every W ≥ 1. **No seed:** it starts from the proved `SortFamBound 2 2 8` (4m), and 8 + 6(m−2) = 6m − 4.
- `seed14_of_from1`: `TwoKeyTopSixFrom1` gives seed 14.
- All three theorems depend only on [propext, Classical.choice, Quot.sound]. Full `lake build` → "Build completed successfully (5837 jobs)."
- **Suggested single lemma:** `theorem piece_step1 : TwoKeyTopSixFrom1`. It replaces both `piece_step` and `piece_seed`. Caveat: the extra case, tying the top pair of a 3-bit sorter family to remove ≥ 6 classes, has not been tested by SAT. A test against the 17-gate 3-bit sorter is the cheap next check.

## One-lemma clean-up (2026-12-20, lead)
- `TheLemma.lean` now has exactly one `sorry`: `theorem one_lemma : TwoKeyTopSixFrom1` (the def is in `SeedFree.lean`). `FromTheLemma.lean` and `SeedFree.lean` have none.
- **Derived from `one_lemma`:**
  - `piece_step : TwoKeyTopSix`;
  - `piece_seed14 : SortFamBound 2 3 14`;
  - `twoKey_six_minus_four` (m ≥ 2);
  - `strictSeparation_three_all` (every W ≥ 1).
- **6m − 2 only as a hypothesis:** `twoKey_six` and `piece_seed` (16) are removed as assumptions. The stronger bound appears only as an explicit hypothesis: `sortFamBound_two_six H h16` and the `_of` theorems in FromTheLemma. The two primed corollaries that used `twoKey_six` were dropped (`sortFamBound_three_of_twoKey_six`, `strictSeparation_open_of_keyStepFour'`). FromTheLemma now imports TwoKeyTopSix, not TheLemma.
- **Axioms:**
  - `#print axioms strictSeparation_three_all` → [propext, sorryAx, Classical.choice, Quot.sound], where sorryAx comes only from `one_lemma`. `TheLemma.lean` is the only non-statement file with a sorry, and that sorry is the one in `one_lemma`.
  - `strictSeparation_three_of_from1` (one_lemma as an explicit argument) → [propext, Classical.choice, Quot.sound].
- Full `lake build` → "Build completed successfully (5837 jobs)."
- **Remaining `declaration uses sorry` warnings:**
  - `Open.lean:17` (`strictSeparation_open`);
  - `Statements.lean:48, 58, 71` (statements 5, 5-wide, 6);
  - `TheLemma.lean:26` (`one_lemma`).

## seed 14 (2026-12-20)
Target `SortFamBound 2 3 14`. **Not proved.** Proved: 12 (`sortFamBound_two_4w`, unchanged).
New file `SortVsCheck/Seed14.lean` (imported by `SortVsCheck.lean`), all theorems conditional, no `sorry`, no axiom:

| Prop (open) | meaning | theorems proved from it |
|---|---|---|
| `Width2Nine` (= `TwoKeyN 2 9`) | two 2-bit keys need 9 classes | `sortFamBound_two_4w_succ_of_nine : SortFamBound 2 w (4w+1)` (w >= 2), `sortFamBound_two_three_13_of_nine`, `two_key_lower_bound_4w_succ_of_nine` |
| `TopKillAt3 k` | top tie at width 3 removes >= k classes (family or dual) | `twoKeyN_three_of_kill : TwoKeyN 2 B -> TwoKeyN 3 (B+k)`, `sortFamBound_two_three_13_of_kill5`, `sortFamBound_two_three_14_of_kill6` |
| `Seed14Remainder := TopKillAt3 6 ∨ (Width2Nine ∧ TopKillAt3 5)` | the two ways to 14 | `seed14_of_remainder : Seed14Remainder -> SortFamBound 2 3 14` |

Build: `export PATH=$HOME/.elan/bin:$PATH; cd sort_vs_check; lake build SortVsCheck.Seed14`.
`#print axioms` of `seed14_of_remainder`, `sortFamBound_two_4w_succ_of_nine`, `sortFamBound_two_three_13_of_nine`,
`sortFamBound_two_three_13_of_kill5`: `[propext, Classical.choice, Quot.sound]`.

Numerics (C++/Python mirrors in `data/twokey22/`, uncertified):
- `Width2Nine` holds: exhaustive set-BFS and ordered DFS find no family of at most 8 classes (both p); consistent with the
  SAT-exact value 9. The 165 known 9-gate circuits all have top-tie kill 6; the 17-gate width-3 circuit has kill 7 (both ties).
- Why not in Lean: the kernel-checked search for 9 needs (a) a classification of the 5-class restricted families
  (337 + 9 per (p, c); the enumeration tree has 436k ordered nodes) and (b) the main search, 292k ordered left-2
  nodes per p without further reductions (35x the size of the `sort22_N8` search; 18.7k with canonical order and the
  symmetric-prefix shape, but that needs a canonical-order lemma not available here). The set-deduplicated form has
  about 9k states and 480k candidate edges per p, which is feasible but needs a new soundness proof for
  deduplicated set states. Not attempted beyond the mirrors.
- `TopKillAt3 5/6`: no proof; solver evidence in `STATUS_twokey6.md` (kill >= 6 on all 1774 enumerated 17-gate families).
