module

public import SortVsCheck.TopBlock

/-!
# The top block of three levels

**`TopBlock3` is REFUTED** (`CircTest.Hid.not_topBlock3`, HiddenRefute.lean: `hid5`, width 5, every
top block-3 vector loses `≤ 16`). Old: open atom of the block route. New: false; the implications
below stay correct but `strictSeparation_three_of_topBlock23` rests on two refuted hypotheses
(`TopBlock2` is refuted too, `not_topBlock2`). Why: hidden levels masked by bottom inputs.
The size-restricted `BlockSix 3` (BlockRoute.lean) is not affected.

`blk3 w c0 c1 c2` ties levels `0, 1, 2` of width `w + 4` (three successive top ties, any values).

* `TopBlock3` (OPEN, no size hypothesis): some tie vector of the top three levels loses `≥ 18`.
* PROVED: `blk3_fam` (residual is a width-`w + 1` sorter family), `blockSix3_of_topBlock3 :
  TopBlock3 → BlockSix 3`, `strictSeparation_three_of_topBlock23 : TopBlock2 → TopBlock3 →`
  three-key separation at every width.

Data (`lake exe blocklossall`, exact): best top block-of-3 loss `≥ 20` on every held circuit of
width `≥ 4` (deepFive4: 24).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Block substitution of the top three levels. -/
def blk3 (w : ℕ) (c0 c1 c2 : Bool) (y : Fin (2 * (w + 1)) → Bool) : Fin (2 * (w + 4)) → Bool :=
  embIns (w + 3) c0 0 (embIns (w + 2) c1 0 (embIns (w + 1) c2 0 y))

theorem blk3_fam {w : ℕ} (c0 c1 c2 : Bool) {S : Finset (BF (2 * (w + 4)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 4) z p)) :
    TwoFam (w + 1) (S.image (precomp (blk3 w c0 c1 c2))) := by
  have e : S.image (precomp (blk3 w c0 c1 c2)) =
      ((S.image (precomp (embIns (w + 3) c0 0))).image (precomp (embIns (w + 2) c1 0))).image
        (precomp (embIns (w + 1) c2 0)) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  rw [e]
  refine ⟨sl_cmp _ (embIns_atom _ _ _) (sl_cmp _ (embIns_atom _ _ _) (sl_cmp _ (embIns_atom _ _ _) hS)), ?_⟩
  exact sort2_embIns_wires c2 0 (sort2_embIns_wires c1 0 (sort2_embIns_wires c0 0 hW))

/-- **OPEN (TopBlock3).** -/
def TopBlock3 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 4))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 4) z p)) →
    ∃ c0 c1 c2 : Bool, N (S.image (precomp (blk3 w c0 c1 c2))) + 18 ≤ N S

theorem blockSix3_of_topBlock3 (H : TopBlock3) : BlockSix 3 := by
  intro m hm S hF _
  obtain ⟨w, rfl⟩ : ∃ w, m = w + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c0, c1, c2, h⟩ := H w S hF.1 hF.2
  exact ⟨_, blk3_fam c0 c1 c2 hF.1 hF.2, by omega⟩

theorem strictSeparation_three_of_topBlock23 (H2 : TopBlock2) (H3 : TopBlock3) {W : ℕ}
    (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_blockSix23 (blockSix2_of_topBlock2 H2) (blockSix3_of_topBlock3 H3) hW

end SortVsCheck

#print axioms SortVsCheck.blockSix3_of_topBlock3
#print axioms SortVsCheck.strictSeparation_three_of_topBlock23
