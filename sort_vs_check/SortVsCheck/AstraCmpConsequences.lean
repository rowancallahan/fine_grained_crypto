module

public import SortVsCheck.AstraPairFinish

@[expose] public section
namespace SortVsCheck
open Cslib.Circuits

/-- The two available slopes cross at width three. -/
theorem cmpLowerOpen_min_three_four :
    CmpLowerOpen (fun w => min (3 * w) (4 * w - 3)) := by
  intro w C hC
  by_cases hw : 3 ≤ w
  · exact (min_le_left _ _).trans (cmp_size_ge_three_mul hw C hC)
  interval_cases w
  · simp
  · exact (min_le_right _ _).trans (cmpLowerAt_four_one C hC)
  · exact (min_le_right _ _).trans (cmpLowerAt_four_two C hC)

theorem twoKeyCheckerTarget_le_three {w : ℕ} (hw : w ≤ 3) : TwoKeyCheckerTarget w := by
  intro C hC
  have := cmpLowerOpen_min_three_four w C ((checksSorted_two_iff C).mp hC)
  change min (3*w) (4*w - 3) ≤ C.size at this
  omega

/-- A smallest two-key checker has size 1, 5, or 9 at width 1, 2, or 3. -/
theorem two_key_checker_minimum_small {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 3) :
    IsLeast {s : ℕ | ∃ C : Circuit (fullSignature 2 Bool) (2*w) 1,
      ChecksSorted B2 C ∧ C.size = s} (4*w - 3) := by
  obtain ⟨⟨C,hC,hsize⟩,lower⟩ :=
    two_key_checker_exact_of_target hw (twoKeyCheckerTarget_le_three hw')
  refine ⟨⟨C,hC,le_antisymm hsize (lower C hC)⟩,?_⟩
  rintro _ ⟨D,hD,rfl⟩
  exact lower D hD

theorem cmpLowerOpen_four_iff_from_four :
    CmpLowerOpen (fun w => 4*w - 3) ↔ ∀ w, 4 ≤ w → TwoKeyCheckerTarget w := by
  rw [cmpLowerOpen_four_iff]
  refine ⟨fun h w _ => h w,fun h w => ?_⟩
  by_cases hw : 4 ≤ w
  · exact h w hw
  · exact twoKeyCheckerTarget_le_three (by omega)

/-- Conditional on the sharing hypothesis, the allowed loss is w + 4. -/
theorem strictSeparation_three_of_noShare_three_mul {K w : ℕ}
    (hn : NoShare3Open K) (hw : 3 ≤ w) (hk : K ≤ w + 4) :
    StrictSeparation 3 w := by
  apply strictSeparation_three_of_cmp_noShare cmpLowerOpen_min_three_four hn (by omega)
  omega

end SortVsCheck
