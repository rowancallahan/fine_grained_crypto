module

public import SortVsCheck.BlockSeq2
public import SortVsCheck.TwoKeyAdaptive

/-! Sequential split, round 3. `MidSeqMax K` (OPEN for K = 5, 6): MidSeq K with the other level-1 value losing at most K. Proved: `topBlock2_of_midSeqMax`, `topFiveAny_of_adaptive`. -/
@[expose] public section

/-! `TopFiveAny` from the adaptive AM-0 core; the level-1-first reduction at the best level-1 value. -/
namespace SortVsCheck
open scoped Classical

theorem embc_eq_embIns (c : Bool) (m : ℕ) : embc c m = embIns m c 0 := by
  funext z
  apply ext_of_key
  intro i
  simp [embc, embIns, Fin.insertNth_zero']

/-- The weakest repo hypothesis for the top five: the adaptive AM-0 core. -/
theorem topFiveAny_of_adaptive (H : TwoKeyAM0OpenAdaptive) : TopFiveAny := fun w S hS hW => by
  obtain ⟨c, h⟩ := step5_exists_of_adaptive H hS hW
  exact ⟨c, by rw [← embc_eq_embIns]; exact h⟩

/-- `MidSeq K` restricted to the better of the two level-1 values. -/
def MidSeqMax (K : ℕ) : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∀ c1 : Bool, N (S.image (precomp (embIns (w + 2) c1 1))) + K = N S →
      N S ≤ N (S.image (precomp (embIns (w + 2) (!c1) 1))) + K →
      ∃ c0 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S

theorem midSeqMax_of_midSeq {K : ℕ} (H : MidSeq K) : MidSeqMax K :=
  fun w S hS hW c1 h _ => H w S hS hW c1 h

theorem topBlock2_of_midSeqMax (H : NonTopFive) (H5 : TopFiveAny) (h5 : MidSeqMax 5)
    (h6 : MidSeqMax 6) : TopBlock2 := by
  intro w S hS hW
  have h1 : (1 : Fin (w + 1 + 2)) ≠ 0 := by simp
  have H' : N (S.image (precomp (embIns (w + 2) false 1))) + 5 ≤ N S ∨
      N (S.image (precomp (embIns (w + 2) true 1))) + 5 ≤ N S := H (w + 1) S hS hW 1 h1
  have hle : ∀ c, N (S.image (precomp (embIns (w + 2) c 1))) ≤ N S := fun c =>
    N_cmp_le _ (embIns_atom _ _ _) _
  obtain ⟨c1, hc, hmax⟩ : ∃ c1, N (S.image (precomp (embIns (w + 2) c1 1))) + 5 ≤ N S ∧
      N (S.image (precomp (embIns (w + 2) c1 1))) ≤ N (S.image (precomp (embIns (w + 2) (!c1) 1))) := by
    rcases Nat.le_total (N (S.image (precomp (embIns (w + 2) false 1))))
        (N (S.image (precomp (embIns (w + 2) true 1)))) with h | h
    · exact ⟨false, by rcases H' with h' | h' <;> omega, h⟩
    · exact ⟨true, by rcases H' with h' | h' <;> omega, h⟩
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (embIns (w + 2) c1 1))) + K = N S :=
    ⟨N S - N (S.image (precomp (embIns (w + 2) c1 1))), by omega⟩
  rcases (show K = 5 ∨ K = 6 ∨ K = 7 ∨ 8 ≤ K by omega) with rfl | rfl | rfl | h
  · obtain ⟨c0, h⟩ := h5 w S hS hW c1 hK (by omega); exact ⟨c0, c1, h⟩
  · obtain ⟨c0, h⟩ := h6 w S hS hW c1 hK (by omega); exact ⟨c0, c1, h⟩
  · obtain ⟨c0, h⟩ := midSeq7_of_topFive H5 w S hS hW c1 hK; exact ⟨c0, c1, h⟩
  · obtain ⟨c0, h⟩ := midSeq_of_ge h w S hS hW c1 hK; exact ⟨c0, c1, h⟩

end SortVsCheck
