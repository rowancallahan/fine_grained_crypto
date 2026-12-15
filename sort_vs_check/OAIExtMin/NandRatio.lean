import SortVsCheck.Nand.Transfer
import OAIExtMin.Discharge

/-!
# Unconditional sort/check ratio in the NAND basis

Transfers `SortVsCheck.Min.sort_check_ratio_unbounded_proved` (basis `B2`) to NAND circuits:
sorter lower bounds transfer with no loss (a NAND circuit is a `B2` circuit of no larger size),
and a `B2` checker converts to a NAND checker at a cost factor `5`.
-/

namespace SortVsCheck.Min
open Cslib.Circuits SortVsCheck SortVsCheck.Nand

/-- **Unconditional NAND sort/check ratio.** For every `C' ≥ 0` and all large `w`, there is a
NAND checker `K` for `2^w` keys of `2w` bits such that every NAND sorter has size at least
`C'` times `K.size`. -/
theorem sort_check_ratio_unbounded_nand :
    ∀ C' : ℝ, 0 ≤ C' → ∀ᶠ w in Filter.atTop,
      ∃ K : Circuit nandSig (2 ^ w * (2 * w)) 1, ChecksSorted nandI K ∧
        ∀ S : Circuit nandSig (2 ^ w * (2 * w)) (2 ^ w * (2 * w)),
          Sorts nandI S → C' * K.size ≤ S.size := by
  obtain ⟨c, η, hc, hη, h⟩ := sort_check_ratio_unbounded_proved
  intro C' hC'
  filter_upwards [h (5 * C') (by positivity), Filter.eventually_ge_atTop 1] with w hw hw1
  obtain ⟨K, hK, -, hS⟩ := hw
  have hn : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  obtain ⟨K', hK', hs'⟩ := checks_nand_of_b2 hn (by omega : 1 ≤ 2 * w) K hK
  refine ⟨K', hK', fun S hS' => ?_⟩
  obtain ⟨S', h', hs⟩ := sorts_b2_of_nand S hS'
  have h1 := hS S' h'
  have h2 : (K'.size : ℝ) ≤ 5 * K.size := by exact_mod_cast hs'
  have h3 : (S'.size : ℝ) ≤ S.size := by exact_mod_cast hs
  nlinarith

end SortVsCheck.Min

#print axioms SortVsCheck.Min.sort_check_ratio_unbounded_nand
