module

public import SortVsCheck.Lift
public import SortVsCheck.KeyZeroSep

/-!
# The cell `(3, 3)`: what remains

`widthStep_layer`: peeling the top layer (`ManyKey.layer`) is a proved width step of `2 * n`.
With it, either finite fact `SortFamBound 3 2 14` or `SortFamBound 2 3 14` (both OPEN) gives
`StrictSeparation 3 3` (checker `19`, sorter family bound `20`).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- **Proved:** one more bit layer costs at least `2 * n` classes. -/
theorem widthStep_layer {n : ℕ} (hn : 2 ≤ n) : WidthStep n (2 * n) := by
  intro w B hw hB S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hl := layer hn hF hS hW
  have ih := hB (S.image (precomp (emb0n n (v + 1)))) (lowSort F) hF.lowSort
    (sl_cmp _ (emb0n_atom n (v + 1)) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      rw [lowSort_pos]
      exact isWire_cmp _ (emb0n_atom n (v + 1)) (hW _))
  omega

/-- Conditional (open hypothesis): three 2-bit keys need 14 classes ⇒ `(3, 3)` separates. -/
theorem strictSeparation_three_three_of_32 (h : SortFamBound 3 2 14) : StrictSeparation 3 3 :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (widthStep_layer (n := 3) (by omega) 2 14 (by omega) h) (by omega)

/-- Conditional (open hypothesis): two 3-bit keys need 14 classes ⇒ `(3, 3)` separates. -/
theorem strictSeparation_three_three_of_23 (h : SortFamBound 2 3 14) : StrictSeparation 3 3 :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_succ (n := 2) (by omega) 3 14 h) (by omega)

end SortVsCheck
