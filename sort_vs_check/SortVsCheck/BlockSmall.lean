module

public import SortVsCheck.TopBlock3Seq
public import SortVsCheck.BlockSeq3
public import SortVsCheck.TopSixRefute
public import SortVsCheck.TopFiveRefute
public import SortVsCheck.MidFive

@[expose] public section

/-!
# Size-restricted replacements for the refuted atoms (`TopBlock2`, `MidSeq 6/7`, `TopSeq 4`)

`blockSix2_of_topBlock2` never uses the size hypothesis `N S + 5 ≤ 6 * (m + 2)` of `BlockSix 2`.
The unrestricted `TopBlock2` is false (BlockTen.lean), so the size hypothesis has to be kept.
With it and the lower bound `6m - 4` one level down (`TwoLB (w + 2)`, the induction hypothesis),
every single tie of a small family loses at most 5, so the sequential cases `K ≥ 6` are vacuous
and only `K = 5` (level-1 first) remains.
-/
namespace SortVsCheck
open scoped Classical

/-- Two-key class lower bound `6m - 4` at width `m` (the induction hypothesis of the block route). -/
def TwoLB (m : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * m)), SL S → (∀ p, IsWire S (fun z => sort2 m z p)) → 6 * m ≤ N S + 4

/-- `TopBlock2` for small families only (what `BlockSix 2` needs). OPEN. -/
def TopBlock2SmallAt (w : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    N S + 5 ≤ 6 * (w + 3) → ∃ c0 c1 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S

theorem blockSix2_of_topBlock2Small (H : ∀ w, TopBlock2SmallAt w) : BlockSix 2 := by
  intro m hm S hF hsm
  obtain ⟨w, rfl⟩ : ∃ w, m = w + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c0, c1, h⟩ := H w S hF.1 hF.2 (by omega)
  exact ⟨_, blk_fam c0 c1 hF.1 hF.2, by omega⟩

/-- `MidSeq K` for small families at width `w + 3`. -/
def MidSeqSmallAt (w K : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    N S + 5 ≤ 6 * (w + 3) →
    ∀ c1 : Bool, N (S.image (precomp (embIns (w + 2) c1 1))) + K = N S →
      ∃ c0 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S

/-- Under the bound one level down, every single tie of a small family loses at most five. -/
theorem small_tie_le_five {w : ℕ} (IH : TwoLB (w + 2)) {S : Finset (BF (2 * (w + 3)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p)) (hsm : N S + 5 ≤ 6 * (w + 3)) (c : Bool)
    (j : Fin (w + 3)) : N S ≤ N (S.image (precomp (embIns (w + 2) c j))) + 5 := by
  have := IH _ (sl_cmp _ (embIns_atom _ _ _) hS) (sort2_embIns_wires c j hW)
  omega

/-- So the cases `K ≥ 6` of the size-restricted sequential atoms are vacuous. -/
theorem midSeqSmallAt_of_ge_six {w K : ℕ} (IH : TwoLB (w + 2)) (hK : 6 ≤ K) : MidSeqSmallAt w K := by
  intro S hS hW hsm c1 h
  have := small_tie_le_five IH hS hW hsm c1 1
  omega

/-- Level-1-first reduction for small families: only the exact-five case is needed. -/
theorem topBlock2SmallAt_of_midFive {w : ℕ} (H : NonTopFive) (IH : TwoLB (w + 2))
    (h5 : MidSeqSmallAt w 5) : TopBlock2SmallAt w := by
  intro S hS hW hsm
  have h1 : (1 : Fin (w + 1 + 2)) ≠ 0 := by simp
  have H' : N (S.image (precomp (embIns (w + 2) false 1))) + 5 ≤ N S ∨
      N (S.image (precomp (embIns (w + 2) true 1))) + 5 ≤ N S := H (w + 1) S hS hW 1 h1
  rcases H' with h | h
  · have := small_tie_le_five IH hS hW hsm false 1
    obtain ⟨c0, h'⟩ := h5 S hS hW hsm false (by omega)
    exact ⟨c0, false, h'⟩
  · have := small_tie_le_five IH hS hW hsm true 1
    obtain ⟨c0, h'⟩ := h5 S hS hW hsm true (by omega)
    exact ⟨c0, true, h'⟩

/-- With the bound two levels down, a small family cannot lose 12 at a top block tie: so
`TopBlock2SmallAt w` (given `TwoLB (w + 1)`) is exactly the induction step `TwoLB (w + 3)`. -/
theorem twoLB_of_topBlock2SmallAt {w : ℕ} (IH : TwoLB (w + 1)) (H : TopBlock2SmallAt w) :
    TwoLB (w + 3) := by
  intro S hS hW
  by_contra hc
  obtain ⟨c0, c1, h⟩ := H S hS hW (by omega)
  have hF := blk_fam c0 c1 hS hW
  have := IH _ hF.1 hF.2
  omega

theorem topBlock2SmallAt_of_twoLB {w : ℕ} (H : TwoLB (w + 3)) : TopBlock2SmallAt w := by
  intro S hS hW hsm
  have := H S hS hW
  omega

end SortVsCheck
