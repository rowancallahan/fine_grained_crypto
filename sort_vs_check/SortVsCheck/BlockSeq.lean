module

public import SortVsCheck.TopBlock
public import SortVsCheck.InteriorFiveSeed
public import SortVsCheck.TopBlockSplitRefute
public import SortVsCheck.BlockTradeoff
public import SortVsCheck.TopBlock3
/-! Sequential view of the top block tie: `blk` = two successive single ties.
Status: `TopSeq K`, `MidSeq K` for K = 4..7 are OPEN (exact-loss single-tie cases); K >= 8 proved.
Proved: `blk_loss_eight` (unconditional), `topBlock2_of_topSeq`, `topBlock2_of_midSeq` (uses `NonTopFive` as hypothesis). -/
@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Top tie, either value, loses at least four. -/
theorem top_loss_four_c {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) (c : Bool) :
    N (S.image (precomp (embIns (w + 1) c 0))) + 4 ≤ N S := by
  have h := top_loss_ge_four hS hW
  cases c
  · exact h.1
  · have := h.2; rw [N_dual_embAt] at this; exact this

/-- The block tie is also: tie level 0 first (inner), then level 1 (outer). -/
theorem blk_comm (w : ℕ) (c0 c1 : Bool) (y : Fin (2 * (w + 1)) → Bool) :
    blk w c0 c1 y = embIns (w + 2) c1 1 (embIns (w + 1) c0 0 y) := by
  apply ext_of_key
  intro i
  funext l
  simp only [blk, embIns, key_ofKeys]
  cases l using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (w + 3)) = (1 : Fin (w + 3)).succAbove 0 := by ext; simp [Fin.succAbove]
    rw [Fin.insertNth_zero', Fin.cons_zero, h0, Fin.insertNth_apply_succAbove,
      Fin.insertNth_zero', Fin.cons_zero]
  | succ l =>
    rw [Fin.insertNth_zero', Fin.cons_succ]
    cases l using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', Fin.cons_zero]
      have h1 : (Fin.succ (0 : Fin (w + 2)) : Fin (w + 3)) = 1 := rfl
      rw [h1, Fin.insertNth_apply_same]
    | succ l =>
      rw [Fin.insertNth_zero', Fin.cons_succ]
      have h2 : (Fin.succ (Fin.succ l) : Fin (w + 3)) = (1 : Fin (w + 3)).succAbove (Fin.succ l) := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      rw [h2, Fin.insertNth_apply_succAbove, Fin.insertNth_zero', Fin.cons_succ]

theorem blk_image' (w : ℕ) (c0 c1 : Bool) (S : Finset (BF (2 * (w + 3)))) :
    S.image (precomp (blk w c0 c1)) =
      (S.image (precomp (embIns (w + 2) c1 1))).image (precomp (embIns (w + 1) c0 0)) := by
  rw [Finset.image_image]
  have : blk w c0 c1 = fun y => embIns (w + 2) c1 1 (embIns (w + 1) c0 0 y) := funext (blk_comm w c0 c1)
  rw [this]; rfl

variable {w : ℕ} {S : Finset (BF (2 * (w + 3)))}

/-- Second step of the level-0-first order: at least four more, either value. -/
theorem blk_second_four (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p)) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + 4 ≤ N (S.image (precomp (embIns (w + 2) c0 0))) := by
  rw [blk_image]
  exact top_loss_four_c (w := w) (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c0 0 hW) c1

/-- Second step of the level-1-first order: at least four more, either value. -/
theorem blk_second_four' (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p)) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + 4 ≤ N (S.image (precomp (embIns (w + 2) c1 1))) := by
  rw [blk_image']
  exact top_loss_four_c (w := w) (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c1 1 hW) c0

/-- **Unconditional:** every top block tie vector loses at least eight. -/
theorem blk_loss_eight (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p)) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + 8 ≤ N S := by
  have h1 : N (S.image (precomp (embIns (w + 2) c0 0))) + 4 ≤ N S :=
    top_loss_four_c (w := w + 1) hS hW c0
  have h2 := blk_second_four hS hW c0 c1
  omega

/-- **Conditional on `NonTopFive`:** for every `c0` some `c1` loses at least nine. -/
theorem blk_loss_nine (H : NonTopFive) (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p))
    (c0 : Bool) : ∃ c1, N (S.image (precomp (blk w c0 c1))) + 9 ≤ N S := by
  have h1 : (1 : Fin (w + 1 + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have H' : N (S.image (precomp (embIns (w + 2) false 1))) + 5 ≤ N S ∨
      N (S.image (precomp (embIns (w + 2) true 1))) + 5 ≤ N S := H (w + 1) S hS hW 1 h1
  rcases H' with h | h
  · exact ⟨false, by have := blk_second_four' hS hW c0 false; omega⟩
  · exact ⟨true, by have := blk_second_four' hS hW c0 true; omega⟩

/-- Top tie first: if the top tie at `c0` loses exactly `K`, some `c1` brings the block to 12. -/
def TopSeq (K : ℕ) : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∀ c0 : Bool, N (S.image (precomp (embIns (w + 2) c0 0))) + K = N S →
      ∃ c1 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S

/-- Level 1 first: if the level-1 tie at `c1` loses exactly `K`, some `c0` brings the block to 12. -/
def MidSeq (K : ℕ) : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∀ c1 : Bool, N (S.image (precomp (embIns (w + 2) c1 1))) + K = N S →
      ∃ c0 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S

theorem topSeq_of_ge {K : ℕ} (hK : 8 ≤ K) : TopSeq K := fun w S hS hW c0 h =>
  ⟨false, by have := blk_second_four hS hW c0 false; omega⟩

theorem midSeq_of_ge {K : ℕ} (hK : 8 ≤ K) : MidSeq K := fun w S hS hW c1 h =>
  ⟨false, by have := blk_second_four' hS hW false c1; omega⟩

/-- **Reduction (unconditional).** Four exact-loss single-tie cases give `TopBlock2`. -/
theorem topBlock2_of_topSeq (h4 : TopSeq 4) (h5 : TopSeq 5) (h6 : TopSeq 6) (h7 : TopSeq 7) :
    TopBlock2 := by
  intro w S hS hW
  have h1 : N (S.image (precomp (embIns (w + 2) false 0))) + 4 ≤ N S :=
    top_loss_four_c (w := w + 1) hS hW false
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (embIns (w + 2) false 0))) + K = N S :=
    ⟨N S - N (S.image (precomp (embIns (w + 2) false 0))), by omega⟩
  have hT : TopSeq K := by
    rcases (show K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ 8 ≤ K by omega) with rfl | rfl | rfl | rfl | h
    exacts [h4, h5, h6, h7, topSeq_of_ge h]
  obtain ⟨c1, h⟩ := hT w S hS hW false hK
  exact ⟨false, c1, h⟩

/-- **Reduction (given `NonTopFive`).** Three exact-loss level-1 cases give `TopBlock2`. -/
theorem topBlock2_of_midSeq (H : NonTopFive) (h5 : MidSeq 5) (h6 : MidSeq 6) (h7 : MidSeq 7) :
    TopBlock2 := by
  intro w S hS hW
  have h1 : (1 : Fin (w + 1 + 2)) ≠ 0 := by simp [Fin.ext_iff]
  obtain ⟨c1, hc⟩ : ∃ c1, N (S.image (precomp (embIns (w + 2) c1 1))) + 5 ≤ N S := by
    have H' : N (S.image (precomp (embIns (w + 2) false 1))) + 5 ≤ N S ∨
        N (S.image (precomp (embIns (w + 2) true 1))) + 5 ≤ N S := H (w + 1) S hS hW 1 h1
    rcases H' with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (embIns (w + 2) c1 1))) + K = N S :=
    ⟨N S - N (S.image (precomp (embIns (w + 2) c1 1))), by omega⟩
  have hT : MidSeq K := by
    rcases (show K = 5 ∨ K = 6 ∨ K = 7 ∨ 8 ≤ K by omega) with rfl | rfl | rfl | h
    exacts [h5, h6, h7, midSeq_of_ge h]
  obtain ⟨c0, h⟩ := hT w S hS hW c1 hK
  exact ⟨c0, c1, h⟩

end SortVsCheck
