module

public import SortVsCheck.Nand.Checker
public import SortVsCheck.KeyZeroSep
public import SortVsCheck.Cell33Theta
public import SortVsCheck.TwoKeyWidth

/-!
# SIDE STATEMENT: NAND basis — sorter lower bounds transferred from B2

Every NAND circuit is a B2 circuit of no larger size (`sorts_b2_of_nand`), so every proved B2
sorter lower bound holds verbatim for NAND sorters.  Margins against `exists_checker_nand`
(`(n-1)(5w-3) + 2(n-2)`): these transferred bounds do NOT separate at any cell with `w ≥ 2`
(e.g. `n = 2`: `4w-1` vs `5w-3`; `n = 3`: `7w-1` vs `10w-4`); NAND-specific gains are needed.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

/-- NAND sorters, general `n ≥ 3`: at least `2nw + n - 3` gates. -/
theorem nand_sorter_general {n w : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w)
    (S : Circuit nandSig (n * w) (n * w)) (hS : Sorts nandI S) : 2 * n * w + n - 3 ≤ S.size :=
  nand_sorter_lower_of_b2 (fun C hC => size_of_sortFamBound (sortFamBound_general hn w hw) C hC) S hS

/-- NAND sorters, two keys, `w ≥ 2`: at least `4w - 1` gates. -/
theorem nand_sorter_two {w : ℕ} (hw : 2 ≤ w)
    (S : Circuit nandSig (2 * w) (2 * w)) (hS : Sorts nandI S) : 4 * w - 1 ≤ S.size :=
  nand_sorter_lower_of_b2 (fun C hC => size_of_sortFamBound (sortFamBound_two hw) C hC) S hS

/-- B2 family bound for three keys, `w ≥ 3`: `7w - 1` (from `sortFamBound_three_three` and
`widthStep_three_seven`). -/
theorem sortFamBound_three_seven {w : ℕ} (hw : 3 ≤ w) : SortFamBound 3 w (7 * w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 3 + k := ⟨w - 3, by omega⟩
  have := sortFamBound_add widthStep_three_seven (by omega) sortFamBound_three_three k
  rwa [show 20 + k * 7 = 7 * (3 + k) - 1 by omega] at this

/-- NAND sorters, three keys, `w ≥ 3`: at least `7w - 1` gates. -/
theorem nand_sorter_three {w : ℕ} (hw : 3 ≤ w)
    (S : Circuit nandSig (3 * w) (3 * w)) (hS : Sorts nandI S) : 7 * w - 1 ≤ S.size :=
  nand_sorter_lower_of_b2 (fun C hC => size_of_sortFamBound (sortFamBound_three_seven hw) C hC) S hS

end SortVsCheck.Nand
