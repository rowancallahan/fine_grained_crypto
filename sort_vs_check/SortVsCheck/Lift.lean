module
public import SortVsCheck.KeyZeroSep
/-!
# Lifting in the width, parameterised

`WidthStep n c` is the one-bit step: one more bit per key costs every sorter family of `n` keys
at least `c` more classes. It is an OPEN property for `c > 2 * n` when `n ≥ 3`. Everything else in
this file is proved and only iterates the step:

* `sortFamBound_add`: `k` steps give `+ k * c` (width `w → w + k`);
* `sortFamBound_double`: doubling `w → 2 * w` is `w` steps, `+ w * c`;
* `strictSeparation_add`, `strictSeparation_double`: if the step is at least the checker's cost per
  bit, `4 * (n - 1)`, a margin at width `w` is kept at every larger width and at `2 * w`.
-/
@[expose] public section
namespace SortVsCheck

/-- One more bit per key costs `c` more classes (family-level, for every base bound `B`). -/
def WidthStep (n c : ℕ) : Prop :=
  ∀ w B : ℕ, 1 ≤ w → SortFamBound n w B → SortFamBound n (w + 1) (B + c)

/-- `k` iterations of the one-bit step. -/
theorem sortFamBound_add {n c : ℕ} (h : WidthStep n c) {w B : ℕ} (hw : 1 ≤ w)
    (hB : SortFamBound n w B) : ∀ k : ℕ, SortFamBound n (w + k) (B + k * c)
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (w + k) (B + k * c) (by omega) (sortFamBound_add h hw hB k)
    rwa [show B + k * c + c = B + (k + 1) * c by ring] at this

/-- Doubling the width is `w` iterations of the one-bit step. -/
theorem sortFamBound_double {n c : ℕ} (h : WidthStep n c) {w B : ℕ} (hw : 1 ≤ w)
    (hB : SortFamBound n w B) : SortFamBound n (2 * w) (B + w * c) := by
  have := sortFamBound_add h hw hB w
  rwa [← two_mul] at this

/-- If the step is at least the checker's `4 * (n - 1)` per bit, a margin at width `w` lifts to
every width `w + k`. -/
theorem strictSeparation_add {n c : ℕ} (hn : 2 ≤ n) (h : WidthStep n c) (hc : 4 * (n - 1) ≤ c)
    {w B : ℕ} (hw : 1 ≤ w) (hB : SortFamBound n w B)
    (hm : (n - 1) * (4 * w - 3) + (n - 2) < B) (k : ℕ) : StrictSeparation n (w + k) := by
  refine strictSeparation_of_sortFamBound hn (by omega) (sortFamBound_add h hw hB k) ?_
  have e : (n - 1) * (4 * (w + k) - 3) = (n - 1) * (4 * w - 3) + k * (4 * (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show 4 * (v + 1 + k) - 3 = 4 * v + 4 * k + 1 by omega,
      show 4 * (v + 1) - 3 = 4 * v + 1 by omega]
    ring
  have := Nat.mul_le_mul_left k hc
  omega

/-- The same for doubling `w → 2 * w`. -/
theorem strictSeparation_double {n c : ℕ} (hn : 2 ≤ n) (h : WidthStep n c)
    (hc : 4 * (n - 1) ≤ c) {w B : ℕ} (hw : 1 ≤ w) (hB : SortFamBound n w B)
    (hm : (n - 1) * (4 * w - 3) + (n - 2) < B) : StrictSeparation n (2 * w) := by
  have := strictSeparation_add hn h hc hw hB hm w
  rwa [← two_mul] at this

/-- The proved general bound, as a family bound: the 2-bit base is `SortFamBound n 2 (5 * n - 3)`. -/
theorem sortFamBound_general {n : ℕ} (hn : 3 ≤ n) (w : ℕ) (hw : 1 ≤ w) :
    SortFamBound n w (2 * n * w + n - 3) :=
  fun S F hF hS hW => BlockZero.sl_many_key_better hn w S F hw hF hS hW

/-- **Lifting from the 2-bit column.** If one more bit costs a sorter of `n ≥ 3` keys strictly
more than the checker's `4 * (n - 1)`, then from the proved 2-bit sorter bound `5 * n - 3`
sorting is strictly larger than checking at every width `2 + k` with `n ≤ k + 3`. -/
theorem strictSeparation_of_two_bit {n c : ℕ} (hn : 3 ≤ n) (h : WidthStep n c)
    (hc : 4 * (n - 1) < c) (k : ℕ) (hk : n ≤ k + 3) : StrictSeparation n (2 + k) := by
  refine strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_add h (by omega) (sortFamBound_general hn 2 (by omega)) k) ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, c = 4 * m + 1 + d := ⟨c - (4 * m + 1), by simp at hc; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 4 * (2 + k) - 3 = 4 * k + 5 by omega]
  have e1 : m * (4 * k + 5) = 4 * (k * m) + 5 * m := by ring
  have e2 : k * (4 * m + 1 + d) = 4 * (k * m) + k + k * d := by ring
  have e3 : 2 * (m + 1) * 2 = 4 * m + 4 := by ring
  rw [e1, e2, e3]
  omega

/-- For three keys the checker's own cost per bit, `8`, is enough, at every width `≥ 2`. -/
theorem strictSeparation_three_of_step (h : WidthStep 3 8) (k : ℕ) : StrictSeparation 3 (2 + k) :=
  strictSeparation_add (by omega) h (by omega) (by omega) (sortFamBound_general (by omega) 2
    (by omega)) (by omega) k

end SortVsCheck
