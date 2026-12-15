module

public import SortVsCheck.Cell43
public import SortVsCheck.Cell33FourBridge

@[expose] public section
namespace SortVsCheck.AstraMatrix

/-- Propagate an arbitrary three-key base without dropping its excess over 6w. -/
theorem from_three (w B : ℕ) (h : SortFamBound 3 w B) :
    ∀ k : ℕ, SortFamBound (3 + k) w (B + 2 * w * k)
  | 0 => by simpa using h
  | k + 1 => by
    rw [show B + 2 * w * (k + 1) = B + 2 * w * k + 2 * w by ring]
    exact sortFamBound_succ (n := 3 + k) (by omega) w _ (from_three w B h k)

/-- Take the stronger of the general bound and the propagated three-key bound. -/
theorem envelope {n w : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w) :
    SortFamBound n w (2 * n * w + max (n - 3) (w - 1)) := by
  rcases le_total (w - 1) (n - 3) with h | h
  · rw [max_eq_left h, ← Nat.add_sub_assoc hn]
    exact sortFamBound_general hn w hw
  rw [max_eq_right h]
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, w = 1 + j := ⟨w - 1, by omega⟩
  rw [show 1 + j - 1 = j by omega,
      show 2 * (3 + k) * (1 + j) + j = 6 + j * 7 + 2 * (1 + j) * k by ring]
  exact from_three _ _ (sortFamBound_add widthStep_three_seven (by decide)
    (show SortFamBound 3 1 6 from sortFamBound_general (by decide) 1 (by decide)) j) k

/-- Conditional propagation of the four-input bound. -/
theorem of_four8 (h : Four8) {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) :
    SortFamBound n w (2 * n * w + w) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, w = 2 + j := ⟨w - 2, by omega⟩
  rw [show 2 * (3 + k) * (2 + j) + (2 + j) = 14 + j * 7 + 2 * (2 + j) * k by ring]
  exact from_three _ _ (sortFamBound_add widthStep_three_seven (by decide)
    (sortFamBound_three_two_of_four8 h) j) k

theorem three_four_of_four8 (h : Four8) : StrictSeparation 3 4 :=
  strictSeparation_of_sortFamBound (by decide) (by decide)
    (of_four8 h (by decide) (by decide)) (by decide)

example : SortFamBound 4 4 35 := envelope (by decide) (by decide)
example : SortFamBound 4 5 44 := envelope (by decide) (by decide)
example (h : Four8) : SortFamBound 4 3 27 := of_four8 h (by decide) (by decide)

end SortVsCheck.AstraMatrix

#print axioms SortVsCheck.AstraMatrix.from_three
#print axioms SortVsCheck.AstraMatrix.envelope
#print axioms SortVsCheck.AstraMatrix.of_four8
#print axioms SortVsCheck.AstraMatrix.three_four_of_four8
