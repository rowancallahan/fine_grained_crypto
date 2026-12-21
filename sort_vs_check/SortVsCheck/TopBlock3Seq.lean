module

public import SortVsCheck.BlockSplitGen
public import SortVsCheck.BlockSeq2

/-!
# TopBlock3 as a sequence of ties

**Status update.** `TopSeq3 4`, `TopSeq3 5`, `TopBlock2`, `TopBlock3` are REFUTED
(`CircTest.Hid.not_topSeq3_4`, `not_topSeq3_5`, `not_topBlock2`, `not_topBlock3`). The reductions
below remain correct implications with false hypotheses. `blk3_loss_twelve`, `blk3_image_top`,
`blk3_image_blk` stay valid. `BlkSeq3 12/13`: status unknown, but only used with `TopBlock2`.

`blk3 w c0 c1 c2` is, definitionally, the top tie at level `0` followed by the block tie `blk` of
the residual's top two levels, and also the block tie `blk` of levels `0, 1` followed by the top tie
of the residual (`blk3_image_top`, `blk3_image_blk`). Class losses therefore add exactly.

PROVED:
* `blk3_loss_twelve`: every top block-3 tie vector loses at least `12` (unconditional: `4 + 8`).
* `topBlock3_of_topSeq3 : TopBlock2 → TopSeq3 4 → TopSeq3 5 → TopBlock3` (top tie at value `0`
  first; losses `≥ 6` are finished by `TopBlock2` on the residual).
* `topBlock3_of_topFive : TopFiveAny → TopBlock2 → TopSeq3 5 → TopBlock3` (hypothesis `TopFiveAny`
  REFUTED: `CircTest.not_topFiveAny`; kept as an implication only).
* `topBlock3_of_blkSeq3 : TopBlock2 → BlkSeq3 12 → BlkSeq3 13 → TopBlock3` (block tie first; losses
  `≥ 14` are finished by the unconditional `4` of the residual's top tie).
* (BlockSplitGen) `topBlock3_of_topSix : TwoKeyTopSix → TopBlock2 → TopBlock3` (hypothesis
  REFUTED: `astraFourFive_tables`).

Live route: `topBlock3_of_topSeq3 : TopBlock2 → TopSeq3 4 → TopSeq3 5 → TopBlock3`.

OPEN: `TopSeq3 4`, `TopSeq3 5`, `BlkSeq3 12`, `BlkSeq3 13` (exact-loss cases). Data
(`lake exe seq3`, exact, 491 circuits of widths 4–8): at width `≥ 4` the cases never occur
(top-tie loss `≥ 6`, block-2 loss `≥ 13`), and every sequence reaches 18.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

theorem blk3_image_top (w : ℕ) (c0 c1 c2 : Bool) (S : Finset (BF (2 * (w + 4)))) :
    S.image (precomp (blk3 w c0 c1 c2)) =
      (S.image (precomp (embIns (w + 3) c0 0))).image (precomp (blk w c1 c2)) := by
  rw [Finset.image_image]; rfl

theorem blk3_image_blk (w : ℕ) (c0 c1 c2 : Bool) (S : Finset (BF (2 * (w + 4)))) :
    S.image (precomp (blk3 w c0 c1 c2)) =
      (S.image (precomp (blk (w + 1) c0 c1))).image (precomp (embIns (w + 1) c2 0)) := by
  rw [Finset.image_image]; rfl

variable {w : ℕ} {S : Finset (BF (2 * (w + 4)))}

/-- **Unconditional:** every top block-3 tie vector loses at least twelve. -/
theorem blk3_loss_twelve (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 4) z p))
    (c0 c1 c2 : Bool) : N (S.image (precomp (blk3 w c0 c1 c2))) + 12 ≤ N S := by
  have h1 : N (S.image (precomp (embIns (w + 3) c0 0))) + 4 ≤ N S := top_loss_four_c (w := w + 2) hS hW c0
  have h2 := blk_loss_eight (w := w) (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c0 0 hW) c1 c2
  rw [blk3_image_top]
  omega

/-- Top tie first: if the top tie at `c0` loses exactly `K`, some `c1, c2` bring the block to 18. -/
def TopSeq3 (K : ℕ) : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 4))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 4) z p)) →
    ∀ c0 : Bool, N (S.image (precomp (embIns (w + 3) c0 0))) + K = N S →
      ∃ c1 c2 : Bool, N (S.image (precomp (blk3 w c0 c1 c2))) + 18 ≤ N S

/-- Block tie first: if `blk` at `(c0, c1)` loses exactly `K`, some `c2` brings the block to 18. -/
def BlkSeq3 (K : ℕ) : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 4))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 4) z p)) →
    ∀ c0 c1 : Bool, N (S.image (precomp (blk (w + 1) c0 c1))) + K = N S →
      ∃ c2 : Bool, N (S.image (precomp (blk3 w c0 c1 c2))) + 18 ≤ N S

/-- A top tie losing `≥ 6` is finished by `TopBlock2` on the residual. -/
theorem topSeq3_of_topBlock2 (H2 : TopBlock2) (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 4) z p))
    (c0 : Bool) (h6 : N (S.image (precomp (embIns (w + 3) c0 0))) + 6 ≤ N S) :
    ∃ c1 c2 : Bool, N (S.image (precomp (blk3 w c0 c1 c2))) + 18 ≤ N S := by
  obtain ⟨c1, c2, h⟩ := H2 w _ (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c0 0 hW)
  exact ⟨c1, c2, by rw [blk3_image_top]; omega⟩

theorem topBlock3_of_topSeq3 (H2 : TopBlock2) (h4 : TopSeq3 4) (h5 : TopSeq3 5) : TopBlock3 := by
  intro w S hS hW
  have h1 : N (S.image (precomp (embIns (w + 3) false 0))) + 4 ≤ N S :=
    top_loss_four_c (w := w + 2) hS hW false
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (embIns (w + 3) false 0))) + K = N S :=
    ⟨N S - N (S.image (precomp (embIns (w + 3) false 0))), by omega⟩
  rcases (show K = 4 ∨ K = 5 ∨ 6 ≤ K by omega) with rfl | rfl | h
  · obtain ⟨c1, c2, h⟩ := h4 w S hS hW false hK; exact ⟨false, c1, c2, h⟩
  · obtain ⟨c1, c2, h⟩ := h5 w S hS hW false hK; exact ⟨false, c1, c2, h⟩
  · obtain ⟨c1, c2, h⟩ := topSeq3_of_topBlock2 H2 hS hW false (by omega); exact ⟨false, c1, c2, h⟩

/-- **Hypothesis REFUTED** (`TopFiveAny`, `CircTest.not_topFiveAny`). -/
theorem topBlock3_of_topFive (H5 : TopFiveAny) (H2 : TopBlock2) (h5 : TopSeq3 5) : TopBlock3 := by
  intro w S hS hW
  obtain ⟨c0, hc0⟩ := H5 (w + 2) S hS hW
  have hc : N (S.image (precomp (embIns (w + 3) c0 0))) + 5 ≤ N S := hc0
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (embIns (w + 3) c0 0))) + K = N S :=
    ⟨N S - N (S.image (precomp (embIns (w + 3) c0 0))), by omega⟩
  rcases (show K = 5 ∨ 6 ≤ K by omega) with rfl | h
  · obtain ⟨c1, c2, h⟩ := h5 w S hS hW c0 hK; exact ⟨c0, c1, c2, h⟩
  · obtain ⟨c1, c2, h⟩ := topSeq3_of_topBlock2 H2 hS hW c0 (by omega); exact ⟨c0, c1, c2, h⟩

theorem topBlock3_of_blkSeq3 (H2 : TopBlock2) (h12 : BlkSeq3 12) (h13 : BlkSeq3 13) : TopBlock3 := by
  intro w S hS hW
  obtain ⟨c0, c1, hb⟩ := H2 (w + 1) S hS hW
  obtain ⟨K, hK⟩ : ∃ K, N (S.image (precomp (blk (w + 1) c0 c1))) + K = N S :=
    ⟨N S - N (S.image (precomp (blk (w + 1) c0 c1))), by omega⟩
  rcases (show K = 12 ∨ K = 13 ∨ 14 ≤ K by omega) with rfl | rfl | h
  · obtain ⟨c2, h⟩ := h12 w S hS hW c0 c1 hK; exact ⟨c0, c1, c2, h⟩
  · obtain ⟨c2, h⟩ := h13 w S hS hW c0 c1 hK; exact ⟨c0, c1, c2, h⟩
  · have hF := blk_fam (w := w + 1) c0 c1 hS hW
    have h4 := top_loss_four_c (w := w) hF.1 hF.2 false
    exact ⟨c0, c1, false, by rw [blk3_image_blk]; omega⟩

end SortVsCheck

#print axioms SortVsCheck.blk3_loss_twelve
#print axioms SortVsCheck.topBlock3_of_topSeq3
#print axioms SortVsCheck.topBlock3_of_topFive
#print axioms SortVsCheck.topBlock3_of_blkSeq3
