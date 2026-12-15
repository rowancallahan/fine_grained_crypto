module

public import SortVsCheck.Cell43
public import SortVsCheck.Chain27Four

/-! # Three keys of four bits: strict separation (unconditional)

Combines `four8` (`Chain27Four.lean`) with the propagation lemmas first written by Astra in
`data/astra/matrix/Bounds.lean`. -/

@[expose] public section
namespace SortVsCheck

/-- Propagate a three-key bound to more keys, adding `2w` per key. -/
theorem sortFamBound_from_three (w B : ℕ) (h : SortFamBound 3 w B) :
    ∀ k : ℕ, SortFamBound (3 + k) w (B + 2 * w * k)
  | 0 => by simpa using h
  | k + 1 => by
    rw [show B + 2 * w * (k + 1) = B + 2 * w * k + 2 * w by ring]
    exact sortFamBound_succ (n := 3 + k) (by omega) w _ (sortFamBound_from_three w B h k)

/-- Every B2 sorter family for `n ≥ 3` keys of `w ≥ 2` bits has at least `2nw + w` classes. -/
theorem sortFamBound_two_n_w_add_w {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) :
    SortFamBound n w (2 * n * w + w) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, w = 2 + j := ⟨w - 2, by omega⟩
  rw [show 2 * (3 + k) * (2 + j) + (2 + j) = 14 + j * 7 + 2 * (2 + j) * k by ring]
  exact sortFamBound_from_three _ _ (sortFamBound_add widthStep_three_seven (by decide)
    (sortFamBound_three_two_of_four8 four8) j) k

/-- Three keys of four bits: sorting needs strictly more gates than checking. -/
theorem strictSeparation_three_four : StrictSeparation 3 4 :=
  strictSeparation_of_sortFamBound (by decide) (by decide)
    (sortFamBound_two_n_w_add_w (by decide) (by decide)) (by decide)

example : SortFamBound 3 3 21 := sortFamBound_two_n_w_add_w (by decide) (by decide)
example : SortFamBound 4 3 27 := sortFamBound_two_n_w_add_w (by decide) (by decide)

end SortVsCheck
