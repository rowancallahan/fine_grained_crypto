module

public import SortVsCheck.KeyZero
public import SortVsCheck.Margins

/-!
# Conditional separations from family-level two-key bounds

`SortFamBound n w B` (in `KeyZero.lean`) says every straight-line family containing the outputs
of a sorter of `n` keys of `w` bits has at least `B` classes. It is an OPEN property for the
values used below; the theorems here are conditional and only transport such a bound:
to circuits (`size_of_sortFamBound`) and, via key zeroing (`sortFamBound_of_two`), from two keys
to three and four keys.

At `w = 8`: a family bound of `44` for two keys gives `StrictSeparation 3 8`, and `58` gives
`StrictSeparation 4 8` (checker sizes `59` and `89`).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- A family bound is a circuit bound. -/
theorem size_of_sortFamBound {n w B : ℕ} (h : SortFamBound n w B)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hC : Sorts B2 C) : B ≤ C.size := by
  have hb := h (gateSet C.program B2) (C.eval B2) hC
    (sl_gateSet C.program B2 (fanInAtMost_two_full C.program))
    (fun p => isWire_wireFunction _ _ _)
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  exact hb.trans ((N_le_card _).trans hc)

/-- A family bound above the checker size separates. -/
theorem strictSeparation_of_sortFamBound {n w B : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    (h : SortFamBound n w B) (hB : (n - 1) * (4 * w - 3) + (n - 2) < B) :
    StrictSeparation n w := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := n) (w := w) hn hw
  exact ⟨K, hK, fun S hS => by have := size_of_sortFamBound h S hS; omega⟩

/-- Conditional: a two-key family bound `B2` with `8w − 5 < B2 + 2w` gives three keys. -/
theorem strictSeparation_three_of_two {w B2 : ℕ} (hw : 1 ≤ w) (h : SortFamBound 2 w B2)
    (hB : 2 * (4 * w - 3) + 1 < B2 + 2 * w) : StrictSeparation 3 w := by
  have h3 := sortFamBound_of_two (n := 3) (by omega) w B2 h
  exact strictSeparation_of_sortFamBound (by omega) hw h3 (by simpa using hB)

/-- Conditional: a two-key family bound `B2` with `12w − 7 < B2 + 4w` gives four keys. -/
theorem strictSeparation_four_of_two {w B2 : ℕ} (hw : 1 ≤ w) (h : SortFamBound 2 w B2)
    (hB : 3 * (4 * w - 3) + 2 < B2 + 2 * w * 2) : StrictSeparation 4 w := by
  have h4 := sortFamBound_of_two (n := 4) (by omega) w B2 h
  exact strictSeparation_of_sortFamBound (by omega) hw h4 (by simpa using hB)

/-- Conditional (open hypothesis): two keys of 8 bits need 44 classes ⇒ `(3, 8)` separates. -/
theorem strictSeparation_three_eight_of_two (h : SortFamBound 2 8 44) : StrictSeparation 3 8 :=
  strictSeparation_three_of_two (by omega) h (by omega)

/-- Conditional (open hypothesis): two keys of 8 bits need 58 classes ⇒ `(4, 8)` separates. -/
theorem strictSeparation_four_eight_of_two (h : SortFamBound 2 8 58) : StrictSeparation 4 8 :=
  strictSeparation_four_of_two (by omega) h (by omega)

/-- Conditional (open hypothesis): three keys of 8 bits need 74 classes ⇒ `(4, 8)` separates. -/
theorem strictSeparation_four_eight_of_three (h : SortFamBound 3 8 74) : StrictSeparation 4 8 :=
  strictSeparation_of_sortFamBound (by omega) (by omega) (sortFamBound_succ (by omega) 8 74 h)
    (by omega)

end SortVsCheck
