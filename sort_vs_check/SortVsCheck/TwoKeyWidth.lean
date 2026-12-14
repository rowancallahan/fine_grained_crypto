module

public import SortVsCheck.Lift
public import SortVsCheck.TwoKeyLift

/-!
# Two keys: the family-level width step

`SortFamBound 2 w B` is equivalent to `TwoKeyN w B`, since every sorting function on two keys is
`sort2 w`. Hence `WidthStep 2 4` and `SortFamBound 2 w (4 * w - 1)` for `w ≥ 2`.
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

theorem IsSort.eq_sort2 {w : ℕ} {F : (Fin (2 * w) → Bool) → Fin (2 * w) → Bool}
    (hF : IsSort F) : F = sort2 w :=
  funext fun z =>
    sorted_rearrangement_unique (hF z).2 (sort2_sorted w z) (hF z).1 (sort2_rearrangement w z)

theorem isSort_sort2 (w : ℕ) : IsSort (sort2 w) :=
  fun z => ⟨sort2_rearrangement w z, sort2_sorted w z⟩

theorem twoKeyN_iff {w B : ℕ} : SortFamBound 2 w B ↔ TwoKeyN w B :=
  ⟨fun h S hS hW => h S (sort2 w) (isSort_sort2 w) hS hW,
   fun h S F hF hS hW => by
    rw [hF.eq_sort2] at hW
    exact h S hS hW⟩

theorem widthStep_two_four : WidthStep 2 4 := by
  intro w B hw h
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  exact twoKeyN_iff.2 (twoKeyN_succ (twoKeyN_iff.1 h))

theorem sortFamBound_two_two : SortFamBound 2 2 7 :=
  twoKeyN_iff.2 sort22_N

theorem sortFamBound_two {w : ℕ} (hw : 2 ≤ w) : SortFamBound 2 w (4 * w - 1) := by
  have := twoKeyN_iff.1 sortFamBound_two_two
  have h := two_key_N_of_base (w₀ := 2) (B := 7) (by omega) this hw
  rw [show 7 + 4 * (w - 2) = 4 * w - 1 by omega] at h
  exact twoKeyN_iff.2 h

end SortVsCheck
