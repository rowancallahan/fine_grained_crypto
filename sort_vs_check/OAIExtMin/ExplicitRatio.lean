import OAIExtMin.Discharge

/-!
# Explicit ratio past a threshold

From `SortVsCheck.Min.sort_check_ratio_unbounded_proved`, instantiated at a fixed ratio `M`.
Explicit: the ratio `M` (e.g. `2`), the shape `n = 2^w` keys of `2w` bits (key width
`= 2·log₂ n`), the checker size bound `4·n·(2w)`.  Only the threshold `w₀` is existential
(non-effective: it comes from the ported openai/math development through `∀ᶠ`).
-/

namespace SortVsCheck.Min
open Cslib.Circuits

/-- For every natural ratio `M` there is a threshold `w₀` such that for every `w ≥ w₀`, with
`n = 2^w` keys of `2w` bits, some `B₂` checker `K` of size `≤ 4·n·2w` satisfies
`M · |K| ≤ |S|` for every `B₂` sorter `S`. -/
theorem sort_check_ratio_nat (M : ℕ) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀,
      ∃ K : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) 1,
        ChecksSorted B2 K ∧ K.size ≤ 4 * (2 * w * 2 ^ w) ∧
        ∀ S : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) (2 ^ w * (2 * w)),
          Sorts B2 S → M * K.size ≤ S.size := by
  obtain ⟨c, η, _, _, h⟩ := sort_check_ratio_unbounded_proved
  obtain ⟨w₀, hw₀⟩ := Filter.eventually_atTop.1 (h M (Nat.cast_nonneg M))
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨K, hK, hKs, hS⟩ := hw₀ w hw
  exact ⟨K, hK, by exact_mod_cast hKs, fun S hSort => by exact_mod_cast hS S hSort⟩

/-- **Ratio 2, explicit shape, only `w₀` existential.** -/
theorem sort_check_ratio_two :
    ∃ w₀ : ℕ, ∀ w ≥ w₀,
      ∃ K : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) 1,
        ChecksSorted B2 K ∧ K.size ≤ 4 * (2 * w * 2 ^ w) ∧
        ∀ S : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) (2 ^ w * (2 * w)),
          Sorts B2 S → 2 * K.size ≤ S.size :=
  sort_check_ratio_nat 2

/-- Same, phrased against every checker: past `w₀`, every sorter is at least twice as large
as the smallest checker (some checker witnesses it). -/
theorem sort_check_ratio_two_min :
    ∃ w₀ : ℕ, ∀ w ≥ w₀,
      ∀ S : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) (2 ^ w * (2 * w)), Sorts B2 S →
        ∃ K : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) 1,
          ChecksSorted B2 K ∧ 2 * K.size ≤ S.size := by
  obtain ⟨w₀, h⟩ := sort_check_ratio_two
  exact ⟨w₀, fun w hw S hS => by
    obtain ⟨K, hK, _, hKS⟩ := h w hw
    exact ⟨K, hK, hKS S hS⟩⟩

end SortVsCheck.Min

#print axioms SortVsCheck.Min.sort_check_ratio_two
#print axioms SortVsCheck.Min.sort_check_ratio_two_min
