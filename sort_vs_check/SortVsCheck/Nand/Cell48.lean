module

public import SortVsCheck.Nand.KeyKill
public import SortVsCheck.Nand.Lower
public import SortVsCheck.Nand.PerBitKill

/-!
# SIDE STATEMENT (NAND basis): the best proved bound at the practice cell `(n, w) = (4, 8)`

Chain: B2 three-key bound `7w - 1 = 55` (`sortFamBound_three_seven`), one B2 key step `+2w = 16`
(`sortFamBound_succ`), class count ≤ NAND function count (`nandFamBound_of_sortFamBound`):
every NAND sorter of 4 keys × 8 bits has at least `71` gates. Checker: at most `115`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

theorem nandFamBound_four_eight : NandFamBound 4 8 71 :=
  nandFamBound_of_sortFamBound (sortFamBound_succ (by norm_num) 8 55 (sortFamBound_three_seven (by norm_num)))

theorem nand_sorter_four_eight (C : Circuit nandSig (4 * 8) (4 * 8)) (hC : Sorts nandI C) :
    71 ≤ C.size :=
  size_of_nandFamBound nandFamBound_four_eight C hC

/-- Improved: every NAND sorter of 4 keys × 8 bits has at least `87` gates
(`nand_sorter_perbit`: `3nw ≤ size + w + 1`). -/
theorem nand_sorter_four_eight_perbit (C : Circuit nandSig (4 * 8) (4 * 8)) (hC : Sorts nandI C) :
    87 ≤ C.size := by
  have := nand_sorter_perbit (n := 4) (w := 8) (by norm_num) (by norm_num) C hC
  omega

/-- The proved NAND checker at `(4, 8)` has at most `115` gates. -/
theorem nand_checker_four_eight :
    ∃ K : Circuit nandSig (4 * 8) 1, ChecksSorted nandI K ∧ K.size ≤ 115 := by
  obtain ⟨K, hK, hs⟩ := exists_checker_nand (n := 4) (w := 8) (by norm_num) (by norm_num)
  exact ⟨K, hK, by norm_num at hs; omega⟩

end SortVsCheck.Nand
