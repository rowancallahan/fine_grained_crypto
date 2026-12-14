module

public import SortVsCheck.Tiny.Sort22c
public import SortVsCheck.TwoKeyWidth

/-!
# Two keys: family bound `4 * w` from the kernel-checked base `sort22_N8`
-/

@[expose] public section

namespace SortVsCheck

/-- `SortFamBound 2 2 8` (kernel-checked base). -/
theorem sortFamBound_two_two_eight : SortFamBound 2 2 8 := twoKeyN_iff.2 sort22_N8

/-- Two `w`-bit keys: every sorter family has at least `4 * w` classes, `w ≥ 2`. -/
theorem sortFamBound_two_4w {w : ℕ} (hw : 2 ≤ w) : SortFamBound 2 w (4 * w) := by
  have h := two_key_N_of_base (w₀ := 2) (B := 8) (by omega) sort22_N8 hw
  rw [show 8 + 4 * (w - 2) = 4 * w by omega] at h
  exact twoKeyN_iff.2 h

end SortVsCheck
