module

public import SortVsCheck.BlockSeq
public import SortVsCheck.TwoKeyFive

/-! Sequential split, round 2. `TopFiveAny` (OPEN): some top tie loses >= 5. Proved: `TopFiveAny → MidSeq 7`, `TopFiveAny → TopSeq 7`, `topBlock2_of_midSeq56`, `topBlock2_of_topFive`. -/
@[expose] public section

/-! Easy cases of the sequential reduction: K = 7 from a top-five hypothesis; K = 4 removed. -/
namespace SortVsCheck
open scoped Classical

/-- **REFUTED:** `SortVsCheck.CircTest.not_topFiveAny` (TopFiveRefute.lean), from a 21-gate width-3 sorter whose top tie loses exactly 4 at both values. Kept for reference; do not use.

Some top tie loses at least five (every width `≥ 2`). OPEN. -/
def TopFiveAny : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 2))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∃ c : Bool, N (S.image (precomp (embIns (w + 1) c 0))) + 5 ≤ N S

theorem topFiveAny_of_thinMasked (H : TwoKeyThinMaskedOpen) : TopFiveAny := fun w S hS hW =>
  ⟨false, by
    have h := step5_of_open H hS hW
    rw [← embAt_zero] at h; exact h⟩

theorem topSeq7_of_topFive (H : TopFiveAny) : TopSeq 7 := by
  intro w S hS hW c0 hK
  obtain ⟨c1, h⟩ := H w _ (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c0 0 hW)
  refine ⟨c1, ?_⟩
  rw [blk_image]; omega

theorem midSeq7_of_topFive (H : TopFiveAny) : MidSeq 7 := by
  intro w S hS hW c1 hK
  obtain ⟨c0, h⟩ := H w _ (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c1 1 hW)
  refine ⟨c0, ?_⟩
  rw [blk_image']; omega

/-- `TopFiveAny` removes the cases `K = 4` and `K = 7` of the top-first reduction. -/
theorem topBlock2_of_topFive (H : TopFiveAny) (h5 : TopSeq 5) (h6 : TopSeq 6) : TopBlock2 := by
  intro w S hS hW
  obtain ⟨c0, h1⟩ : ∃ c0, N (S.image (precomp (embIns (w + 2) c0 0))) + 5 ≤ N S := H (w + 1) S hS hW
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (embIns (w + 2) c0 0))) + K = N S :=
    ⟨N S - N (S.image (precomp (embIns (w + 2) c0 0))), by omega⟩
  have hT : TopSeq K := by
    rcases (show K = 5 ∨ K = 6 ∨ K = 7 ∨ 8 ≤ K by omega) with rfl | rfl | rfl | h
    exacts [h5, h6, topSeq7_of_topFive H, topSeq_of_ge h]
  obtain ⟨c1, h⟩ := hT w S hS hW c0 hK
  exact ⟨c0, c1, h⟩

/-- Level-1-first reduction with `K = 7` discharged. -/
theorem topBlock2_of_midSeq56 (H : NonTopFive) (H5 : TopFiveAny) (h5 : MidSeq 5) (h6 : MidSeq 6) :
    TopBlock2 := topBlock2_of_midSeq H h5 h6 (midSeq7_of_topFive H5)

end SortVsCheck
