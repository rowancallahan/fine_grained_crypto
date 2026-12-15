import OAIExtMin.NandRatio

/-!
# NAND sorter lower bound with growing coefficient (absolute form)

`sorter_lower_proved` (B2) transferred to NAND circuits. For `N = 2w·2^w`, every NAND sorter of
`n ≥ 2^w` keys of `k ≥ 2w` bits has size at least `c·N·w^η − 4N` (`c, η > 0` existential,
threshold in `w` existential).  Consequently, for every fixed `M`, past a threshold in `w`,
every such sorter has size at least `M·N`.  Nothing here is explicit in `η` or the threshold.
-/

namespace SortVsCheck.Min
open Cslib.Circuits SortVsCheck SortVsCheck.Nand

theorem sorter_lower_nand :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ w in Filter.atTop, ∀ n k : ℕ, 2 ^ w ≤ n → 2 * w ≤ k →
      ∀ S : Circuit nandSig (n * k) (n * k), Sorts nandI S →
        c * ((2 * w) * 2 ^ w : ℝ) * (w : ℝ) ^ η - 4 * ((2 * w) * 2 ^ w : ℝ) ≤ S.size := by
  obtain ⟨c, η, hc, hη, h⟩ := sorter_lower_proved
  refine ⟨c, η, hc, hη, ?_⟩
  filter_upwards [h] with w hw n k hn hk S hS
  obtain ⟨S', h', hs⟩ := sorts_b2_of_nand S hS
  have h1 := hw n k hn hk S' h'
  have h3 : (S'.size : ℝ) ≤ S.size := by exact_mod_cast hs
  linarith

/-- For every `M`, eventually every NAND sorter on `n ≥ 2^w` keys of `k ≥ 2w` bits has at least
`M·(2w·2^w)` gates. -/
theorem sorter_nand_multiple (M : ℝ) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ w in Filter.atTop, ∀ n k : ℕ, 2 ^ w ≤ n → 2 * w ≤ k →
      ∀ S : Circuit nandSig (n * k) (n * k), Sorts nandI S →
        M * ((2 * w) * 2 ^ w : ℝ) ≤ S.size := by
  obtain ⟨c, η, hc, hη, h⟩ := sorter_lower_nand
  refine ⟨c, η, hc, hη, ?_⟩
  have hpow : ∀ᶠ w : ℕ in Filter.atTop, (M + 4) / c ≤ (w : ℝ) ^ η :=
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h, hpow] with w hw hp n k hn hk S hS
  have h1 := hw n k hn hk S hS
  have hN0 : (0 : ℝ) ≤ (2 * w) * 2 ^ w := by positivity
  have : M + 4 ≤ c * (w : ℝ) ^ η := by
    have := mul_le_mul_of_nonneg_left hp hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  nlinarith [mul_nonneg hN0 (sub_nonneg.2 this)]

end SortVsCheck.Min

#print axioms SortVsCheck.Min.sorter_lower_nand
#print axioms SortVsCheck.Min.sorter_nand_multiple
