module

public import SortVsCheck.BottomPeel
public import SortVsCheck.TwoKeyBase8

/-!
# Two keys: the bottom-peel step as one named statement

`TwoBottomOpen`: every two-key sorter family of width `w+1` (`w ≥ 2`) admits a valid bottom
substitution (constants, prefix literals, signed bottom-independent wires; `bottomPeel`)
removing five classes.  With the proved base `SortFamBound 2 2 8` it gives `5w - 2`.
-/

@[expose] public section
namespace SortVsCheck

/-- **OPEN.** The two-key bottom step. -/
def TwoBottomOpen : Prop := ∀ w : ℕ, 2 ≤ w → BottomKill 2 w 5

theorem sortFamBound_two_of_bottom (H : TwoBottomOpen) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 2 w (5 * w - 2) := by
  induction w, hw using Nat.le_induction with
  | base => simpa using sortFamBound_two_4w (w := 2) le_rfl
  | succ v hv ih =>
    have := sortFamBound_succ_of_bottomKill (H v hv) ih
    rwa [show 5 * v - 2 + 5 = 5 * (v + 1) - 2 by omega] at this

end SortVsCheck
