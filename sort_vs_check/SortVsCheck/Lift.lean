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

end SortVsCheck
