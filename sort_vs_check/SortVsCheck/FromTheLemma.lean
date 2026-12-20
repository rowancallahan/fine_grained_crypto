module

public import SortVsCheck.TheLemma
public import SortVsCheck.Statements

/-!
# What follows from `twoKey_six` alone

* `sortFamBound_of_twoKey_six`, `sortFamBound_three_of_twoKey_six`: the iterated key-zero bound
  `6w - 2 + 2w(n - 2)` for `n` keys, and `8w - 2` for three keys (`w ≥ 4`).
* `iter_margin_iff`: the iterated bound beats the checker exactly for `n ≤ 3`. So `twoKey_six`
  with the proved `2w`-per-key step separates `n = 3` and nothing larger.
* Conditional on one more short statement (`KeyStepFour`, a `4w - 2` step per key from three keys on):
  `strictSeparation_open_of_keyStepFour` (all `n ≥ 3`, `w ≥ 3`).
* One closed-form statement `NKeySlope` that implies both `twoKey_six` and `KeyStepFour`'s
  consequence `strictSeparation_open`.
* `constGap_of_slope`: what the constant-factor gap needs.

The `_of_` theorems take `twoKey_six` as an explicit argument `H2`, so `#print axioms` on them
shows no `sorryAx`. The corollaries that instantiate `H2 := twoKey_six` are conditional on it.
-/

@[expose] public section
namespace SortVsCheck
open Cslib.Circuits

theorem sortFamBound_mono {n w B B' : ℕ} (h : SortFamBound n w B) (hB : B' ≤ B) :
    SortFamBound n w B' :=
  fun S F hF hS hW => hB.trans (h S F hF hS hW)

/-- `n` keys of `w ≥ 4` bits: `6w - 2 + 2w(n - 2)` classes (key-zero iteration). -/
theorem sortFamBound_of_twoKey_six_of
    (H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) {n w : ℕ} (hn : 2 ≤ n) (hw : 4 ≤ w) :
    SortFamBound n w (6 * w - 2 + 2 * w * (n - 2)) :=
  sortFamBound_of_two hn w _ (H2 w hw)

theorem sortFamBound_three_of_twoKey_six_of
    (H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) {w : ℕ} (hw : 4 ≤ w) :
    SortFamBound 3 w (8 * w - 2) :=
  sortFamBound_mono (sortFamBound_of_twoKey_six_of H2 (n := 3) (by omega) hw) (by omega)

theorem sortFamBound_three_of_twoKey_six {w : ℕ} (hw : 4 ≤ w) : SortFamBound 3 w (8 * w - 2) :=
  sortFamBound_three_of_twoKey_six_of twoKey_six hw

/-- Where the iterated bound beats the checker `(n-1)(4w-3) + (n-2)`: exactly for `n ≤ 3`. -/
theorem iter_margin_iff {n w : ℕ} (hn : 2 ≤ n) (hw : 4 ≤ w) :
    ((n - 1) * (4 * w - 3) + (n - 2) < 6 * w - 2 + 2 * w * (n - 2)) ↔ n ≤ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, w = 4 + j := ⟨w - 4, by omega⟩
  have e1 : 2 + k - 1 = k + 1 := by omega
  have e2 : 2 + k - 2 = k := by omega
  have e3 : 4 * (4 + j) - 3 = 4 * j + 13 := by omega
  have e4 : 6 * (4 + j) - 2 = 6 * j + 22 := by omega
  rw [e1, e2, e3, e4]
  rcases k with _ | _ | k
  · simp; omega
  · constructor <;> intro _ <;> omega
  · constructor
    · intro h; nlinarith
    · intro h; omega

/-- Three keys of `w ≥ 4` bits separate, from `twoKey_six` (directly, `8w - 2 > 8w - 5`). -/
theorem strictSeparation_three_direct_of {H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)}
    {w : ℕ} (hw : 4 ≤ w) : StrictSeparation 3 w :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_three_of_twoKey_six_of H2 hw) (by omega)

/-! ### A per-key step from three keys on -/

/-- **Proposed single statement (not proved).** From three keys on, one more key costs `4w - 2`
more classes (the checker's per-key slope). -/
def KeyStepFour : Prop :=
  ∀ n w B : ℕ, 3 ≤ n → 3 ≤ w → SortFamBound n w B → SortFamBound (n + 1) w (B + 4 * w - 2)

/-- Base for the step: three keys, `8w - 4` classes, every `w ≥ 3`. -/
theorem sortFamBound_three_base_of
    (H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) {w : ℕ} (hw : 3 ≤ w) :
    SortFamBound 3 w (8 * w - 4) := by
  rcases Nat.lt_or_ge w 4 with h | h
  · obtain rfl : w = 3 := by omega
    exact sortFamBound_mono (sortFamBound_three_seven_mul (A := 3) (by omega)) (by omega)
  · exact sortFamBound_mono (sortFamBound_three_of_twoKey_six_of H2 h) (by omega)

theorem sortFamBound_nKeys_of_keyStepFour
    (H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) (HK : KeyStepFour) {w : ℕ} (hw : 3 ≤ w) :
    ∀ k : ℕ, SortFamBound (3 + k) w ((4 * w - 2) * (2 + k)) := by
  intro k
  induction k with
  | zero => exact sortFamBound_mono (sortFamBound_three_base_of H2 hw) (by omega)
  | succ k ih =>
    have h := HK (3 + k) w _ (by omega) hw ih
    refine sortFamBound_mono h ?_
    have : (4 * w - 2) * (2 + (k + 1)) = (4 * w - 2) * (2 + k) + (4 * w - 2) := by ring
    omega

/-- **`strictSeparation_open` from `twoKey_six` and `KeyStepFour`.** -/
theorem strictSeparation_open_of_keyStepFour
    (H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) (HK : KeyStepFour)
    (n w : ℕ) (hn : 3 ≤ n) (hw : 3 ≤ w) : StrictSeparation n w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  refine strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_nKeys_of_keyStepFour H2 HK hw k) ?_
  obtain ⟨c, hc⟩ : ∃ c, c + 3 = 4 * w - 2 + 1 := ⟨4 * w - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 3 := ⟨w - 3, by omega⟩
  have e1 : 3 + k - 1 = k + 2 := by omega
  have e2 : 3 + k - 2 = k + 1 := by omega
  have e3 : 4 * (v + 3) - 3 = 4 * v + 9 := by omega
  have e4 : 4 * (v + 3) - 2 = 4 * v + 10 := by omega
  rw [e1, e2, e3, e4]
  nlinarith

theorem strictSeparation_open_of_keyStepFour' (HK : KeyStepFour) (n w : ℕ) (hn : 3 ≤ n) (hw : 3 ≤ w) :
    StrictSeparation n w :=
  strictSeparation_open_of_keyStepFour twoKey_six HK n w hn hw

/-! ### One closed-form statement covering both -/

/-- **Proposed single statement (not proved).** `n` keys of `w` bits need `6w - 2 + 4w(n - 2)`
classes (slope `4w` per key; for `n = 2` this is `twoKey_six`). The `n = 2, w = 3` case is
excluded (it would claim `SORT(2,3) ≥ 16`). -/
def NKeySlope : Prop :=
  ∀ n w : ℕ, 2 ≤ n → 3 ≤ w → (4 ≤ w ∨ 3 ≤ n) → SortFamBound n w (6 * w - 2 + 4 * w * (n - 2))

theorem twoKey_six_of_nKeySlope (H : NKeySlope) (m : ℕ) (hm : 4 ≤ m) :
    SortFamBound 2 m (6 * m - 2) := by
  have := H 2 m le_rfl (by omega) (Or.inl hm)
  simpa using this

theorem strictSeparation_open_of_nKeySlope (H : NKeySlope) (n w : ℕ) (hn : 3 ≤ n) (hw : 3 ≤ w) :
    StrictSeparation n w := by
  refine strictSeparation_of_sortFamBound (by omega) (by omega) (H n w (by omega) hw (Or.inr hn)) ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 3 := ⟨w - 3, by omega⟩
  have e1 : 3 + k - 1 = k + 2 := by omega
  have e2 : 3 + k - 2 = k + 1 := by omega
  have e3 : 4 * (v + 3) - 3 = 4 * v + 9 := by omega
  have e4 : 6 * (v + 3) - 2 = 6 * v + 16 := by omega
  rw [e1, e2, e3, e4]
  nlinarith

/-! ### Constant-factor gap: what it needs -/

/-- A slope strictly above `4` per key and bit (here `9/2`), for all `w ≥ 1` and `n ≥ 22`, gives
`sorting_checking_constant_gap`. `twoKey_six` and `2w` per key give slope `2`, and `NKeySlope`
slope `4`: neither suffices. -/
theorem constGap_of_slope
    (H : ∀ n w : ℕ, 22 ≤ n → 1 ≤ w → SortFamBound n w ((9 * n * w + 1) / 2)) :
    ∃ a b d n₀ : ℕ, b < a ∧ ∀ n w : ℕ, n₀ ≤ n → 1 ≤ w →
      (∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧ d * C.size ≤ b * n * w) ∧
      (∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C → a * n * w ≤ d * C.size) := by
  refine ⟨9, 8, 2, 22, by decide, fun n w hn hw => ⟨?_, fun C hC => ?_⟩⟩
  · obtain ⟨C, hC, hs⟩ := exists_checker_B2_linear (n := n) (w := w) (by omega) hw
    exact ⟨C, hC, by nlinarith⟩
  · have := size_of_sortFamBound (H n w hn hw) C hC
    omega


/-! ### A weaker single lemma suffices for three keys -/

/-- `6m − 4` for two keys (2 below `twoKey_six`) already separates three keys of `w ≥ 4` bits:
one key step adds `2w`, giving `8w − 4 > 8w − 5`, the checker. -/
theorem strictSeparation_three_of_sixMinusFour
    (H : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 4)) {w : ℕ} (hw : 4 ≤ w) :
    StrictSeparation 3 w :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_succ (n := 2) (by omega) w _ (H w hw)) (by omega)

/-- And it is implied by `twoKey_six`. -/
theorem sixMinusFour_of_twoKey_six (H2 : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) :
    ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 4) :=
  fun m hm => sortFamBound_mono (H2 m hm) (by omega)

end SortVsCheck

#print axioms SortVsCheck.sortFamBound_three_of_twoKey_six_of
#print axioms SortVsCheck.strictSeparation_three_direct_of
#print axioms SortVsCheck.iter_margin_iff
#print axioms SortVsCheck.strictSeparation_open_of_keyStepFour
#print axioms SortVsCheck.strictSeparation_open_of_keyStepFour'
#print axioms SortVsCheck.twoKey_six_of_nKeySlope
#print axioms SortVsCheck.strictSeparation_open_of_nKeySlope
#print axioms SortVsCheck.constGap_of_slope
