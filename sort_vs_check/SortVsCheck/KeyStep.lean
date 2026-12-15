module
public import SortVsCheck.Cell33Eight
/-!
# A strong key step, conditional

`KeyStepStrong c` (OPEN for `c w > 2 * w`; `sortFamBound_succ` proves `c w = 2 * w`): one more key
costs every sorter family `c w` more classes.  Everything else here is proved and conditional.

* `sortFamBound_of_three_step`: iterate from three keys, `B + (n-3) * c w`.
* `strictSeparation_of_keyStepStrong`: `KeyStepStrong (4w-2)` and a row-3 family bound `8w-4`
  give `StrictSeparation n w` (margin exactly `1` at every `n`).
* `strictSeparation_all_of_strong`: with `ThinMaskedOpen3`, `L8Theta` supplying row 3, all `n ≥ 3`, `w ≥ 2`.
  `ThinMaskedOpen3` is FALSE; the live versions are `*_small` in `Cell33ThinFix.lean`.
-/
@[expose] public section
namespace SortVsCheck
open Cslib.Circuits

/-- One more key (`n ≥ 3`) costs `c w` more classes, for every base bound `B`. -/
def KeyStepStrong (c : ℕ → ℕ) : Prop :=
  ∀ n w B : ℕ, 3 ≤ n → 1 ≤ w → SortFamBound n w B → SortFamBound (n + 1) w (B + c w)

theorem sortFamBound_of_three_step {c : ℕ → ℕ} (h : KeyStepStrong c) {w B : ℕ} (hw : 1 ≤ w)
    (hB : SortFamBound 3 w B) : ∀ k : ℕ, SortFamBound (3 + k) w (B + k * c w)
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (3 + k) w _ (by omega) hw (sortFamBound_of_three_step h hw hB k)
    rwa [show B + k * c w + c w = B + (k + 1) * c w by ring] at this

/-- General margin statement: whatever `c` is, a row-3 bound `B` and a step `c` separate `n`
as soon as `(n-1)(4w-3)+(n-2) < B + (n-3) c w`. -/
theorem strictSeparation_of_keyStepStrong_gen {c : ℕ → ℕ} (h : KeyStepStrong c) {n w B : ℕ}
    (hn : 3 ≤ n) (hw : 1 ≤ w) (hB : SortFamBound 3 w B)
    (hm : (n - 1) * (4 * w - 3) + (n - 2) < B + (n - 3) * c w) : StrictSeparation n w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  have := sortFamBound_of_three_step h hw hB k
  exact strictSeparation_of_sortFamBound (by omega) hw this (by simpa using hm)

/-- The arithmetic: with `c w = 4w-2` and row-3 bound `8w-4` the margin is exactly `1`. -/
theorem keyStep_arith {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) :
    (n - 1) * (4 * w - 3) + (n - 2) < (8 * w - 4) + (n - 3) * (4 * w - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
  rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
    show 3 + k - 3 = k by omega, show 4 * (v + 2) - 3 = 4 * v + 5 by omega,
    show 4 * (v + 2) - 2 = 4 * v + 6 by omega, show 8 * (v + 2) - 4 = 8 * v + 12 by omega]
  nlinarith

theorem strictSeparation_of_keyStepStrong (h : KeyStepStrong (fun w => 4 * w - 2)) {n w : ℕ}
    (hn : 3 ≤ n) (hw : 2 ≤ w) (hB : SortFamBound 3 w (8 * w - 4)) : StrictSeparation n w :=
  strictSeparation_of_keyStepStrong_gen h hn (by omega) hB (keyStep_arith hn hw)

/-- Row 3 from the width step: `SortFamBound 3 w (8w-4)` for `w ≥ 2`. -/
theorem sortFamBound_three_of_widthStep (H : WidthStep 3 8) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 3 w (8 * w - 4) := by
  have := sortFamBound_add H (w := 2) (B := 2 * 3 * 2 + 3 - 3) (by omega)
    (sortFamBound_general (by omega) 2 (by omega)) (w - 2)
  rw [show 2 + (w - 2) = w by omega] at this
  have e : 2 * 3 * 2 + 3 - 3 + (w - 2) * 8 = 8 * w - 4 := by omega
  rwa [e] at this

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. `KeyStepStrong (4w-2)` plus the open row-3 inputs give strict
separation for all `n ≥ 3`, `w ≥ 2`. -/
theorem strictSeparation_all_of_strong (hK : KeyStepStrong (fun w => 4 * w - 2))
    (H1 : ThinMaskedOpen3) (H2 : L8Theta) {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) :
    StrictSeparation n w :=
  strictSeparation_of_keyStepStrong hK hn hw (sortFamBound_three_of_widthStep (widthStep_three_eight_of H1 H2) hw)


/-! ### Thresholded linear key step -/

/-- OPEN.  For `n ≥ n0`, `w ≥ w0`, one more key costs `a * w - K` more classes. -/
def KeyStepLin (a K w0 n0 : ℕ) : Prop :=
  ∀ n w B : ℕ, n0 ≤ n → w0 ≤ w → SortFamBound n w B → SortFamBound (n + 1) w (B + (a * w - K))

theorem sortFamBound_of_lin {a K w0 n0 : ℕ} (h : KeyStepLin a K w0 n0) {w B : ℕ} (hw : w0 ≤ w)
    (hB : SortFamBound n0 w B) : ∀ k : ℕ, SortFamBound (n0 + k) w (B + k * (a * w - K))
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (n0 + k) w _ (by omega) hw (sortFamBound_of_lin h hw hB k)
    rwa [show B + k * (a * w - K) + (a * w - K) = B + (k + 1) * (a * w - K) by ring] at this

/-- Generic closing lemma: base bound at `n0` plus the linear step and a margin inequality. -/
theorem strictSeparation_of_lin {a K w0 n0 n w B : ℕ} (h : KeyStepLin a K w0 n0) (hn : n0 ≤ n)
    (hn2 : 2 ≤ n0) (hw : w0 ≤ w) (hw1 : 1 ≤ w) (hB : SortFamBound n0 w B)
    (hm : (n - 1) * (4 * w - 3) + (n - 2) < B + (n - n0) * (a * w - K)) :
    StrictSeparation n w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = n0 + k := ⟨n - n0, by omega⟩
  have := sortFamBound_of_lin h hw hB k
  exact strictSeparation_of_sortFamBound (by omega) hw1 this (by simpa using hm)

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. **(i)** `a = 4`, slack `K ≤ 2`, from three keys, with the row-3 conditional:
exact margin `1 - (n-3)(2-K)`-free: strict separation for all `n ≥ 3`, `w ≥ 2`. -/
theorem strictSeparation_of_lin_four {K : ℕ} (hK : K ≤ 2) (h : KeyStepLin 4 K 2 3)
    (H1 : ThinMaskedOpen3) (H2 : L8Theta) {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) :
    StrictSeparation n w := by
  refine strictSeparation_of_lin h hn (by omega) hw (by omega)
    (sortFamBound_three_of_widthStep (widthStep_three_eight_of H1 H2) hw) ?_
  have := keyStep_arith hn hw
  have h2 : (n - 3) * (4 * w - 2) ≤ (n - 3) * (4 * w - K) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **(ii)** `a = 5`, `K = 8`, `w0 = 16`, `n0 = 3` (base: the PROVED `6 w` bound for three keys):
for `n ≥ 12`, `w ≥ 16` every sorter has at least `17/16` of the checker's size. -/
theorem sorter_ratio_of_lin_five (h : KeyStepLin 5 8 16 3) {n w : ℕ} (hn : 12 ≤ n) (hw : 16 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        17 * C.size ≤ 16 * S.size := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := n) (w := w) (by omega) (by omega)
  refine ⟨C, hC, fun S hS => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  have hb := sortFamBound_of_lin h (w := w) (by omega)
    (sortFamBound_general (n := 3) (by omega) w (by omega)) k
  have := size_of_sortFamBound hb S hS
  have e : 2 * 3 * w + 3 - 3 = 6 * w := by omega
  rw [e] at this
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 16 := ⟨w - 16, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
  rw [show 3 + (j + 9) - 1 = j + 11 by omega, show 3 + (j + 9) - 2 = j + 10 by omega,
    show 4 * (v + 16) - 3 = 4 * v + 61 by omega] at hs
  rw [show 5 * (v + 16) - 8 = 5 * v + 72 by omega] at this
  nlinarith

end SortVsCheck
