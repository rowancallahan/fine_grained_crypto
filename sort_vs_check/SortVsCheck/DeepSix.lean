module

public import SortVsCheck.LostSets
public import SortVsCheck.BlockRoute

/-!
# DeepSix: a deep level loses six

`DeepSix` (OPEN, no size hypothesis): every two-key sorter family of width `m ≥ 4` has a level
`j ≥ 2` and a tie value with exact loss `≥ 6`. `DeepSixSmall` (OPEN): the same for families with
`N ≤ 6m − 5` only (implied by `DeepSix`). Ties as in `SixthSplit` (`S2`): value `0` is
`precomp (embAt w j)` on `S`, value `1` is the same on `S.image dual`.

Proved assemblies (only finite base hypotheses remain):
* `deepSix_from_width3`: `DeepSixSmall` + `SortFamBound 2 3 14` ⇒ `6m − 4` for every `m ≥ 3`.
* `deepSix_from_width4`: `DeepSixSmall` + `SortFamBound 2 4 20` ⇒ `6m − 4` for every `m ≥ 4`
  (weakest single base: width 3 + `DeepSixSmall` gives it).
* `base4_of_blockSix2At2`: the width-4 base from the proved width-2 base and `BlockSix2At2`,
  the instance of `BlockSix 2` (BlockRoute.lean) at residual width 2 only.
* Three-key separation at every width from each of these.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- **REFUTED:** `SortVsCheck.CircTest.not_deepSix` (DeepSixRefute.lean), from a 28-gate width-4 sorter losing exactly 5 at every tie of levels 2 and 3. Kept for reference; `DeepSixSmall` is unaffected. -/
def DeepSix : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∃ j : Fin (w + 2), 2 ≤ j.val ∧
      (N (S.image (precomp (embAt w j))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (embAt w j))) + 6 ≤ N S)

/-- **OPEN (DeepSixSmall).** `DeepSix` for families with `N ≤ 6m − 5`. -/
def DeepSixSmall : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → N S + 5 ≤ 6 * (w + 2) →
    ∃ j : Fin (w + 2), 2 ≤ j.val ∧
      (N (S.image (precomp (embAt w j))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (embAt w j))) + 6 ≤ N S)

theorem deepSixSmall_of_deepSix (H : DeepSix) : DeepSixSmall :=
  fun w hw S hS _ => H w hw S hS

/-- One step `w + 1 → w + 2` (`w ≥ 2`). -/
theorem deepSix_step (H : DeepSixSmall) {w : ℕ} (hw : 2 ≤ w)
    (hb : SortFamBound 2 (w + 1) (6 * (w + 1) - 4)) :
    SortFamBound 2 (w + 2) (6 * (w + 2) - 4) := by
  refine twoKeyN_iff.mpr fun S hS hW => ?_
  by_contra hc
  obtain ⟨j, -, h | h⟩ := H w hw S ⟨hS, hW⟩ (by omega)
  · have := twoKeyN_iff.mp hb _ (tie0_fam j hS hW).1 (tie0_fam j hS hW).2
    omega
  · have := twoKeyN_iff.mp hb _ (tie1_fam j hS hW).1 (tie1_fam j hS hW).2
    omega

/-- From a base at width `b ≥ 3`: `6m − 4` for every `m ≥ b`. -/
theorem deepSix_from_base (H : DeepSixSmall) {b : ℕ} (hb3 : 3 ≤ b)
    (base : SortFamBound 2 b (6 * b - 4)) : ∀ k, SortFamBound 2 (b + k) (6 * (b + k) - 4)
  | 0 => by simpa using base
  | k + 1 => by
    have := deepSix_step H (w := b + k - 1) (by omega)
      (by rw [show b + k - 1 + 1 = b + k by omega]; exact deepSix_from_base H hb3 base k)
    rwa [show b + k - 1 + 2 = b + (k + 1) by omega] at this

theorem deepSix_from_width3 (H : DeepSixSmall) (h14 : SortFamBound 2 3 14) :
    ∀ m, 3 ≤ m → SortFamBound 2 m (6 * m - 4) := fun m hm => by
  have := deepSix_from_base H (b := 3) le_rfl (by simpa using h14) (m - 3)
  rwa [show 3 + (m - 3) = m by omega] at this

theorem deepSix_from_width4 (H : DeepSixSmall) (h20 : SortFamBound 2 4 20) :
    ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 4) := fun m hm => by
  have := deepSix_from_base H (b := 4) (by omega) (by simpa using h20) (m - 4)
  rwa [show 4 + (m - 4) = m by omega] at this

/-- The width-3 base plus `DeepSixSmall` gives the width-4 base (so width 4 is the weaker base). -/
theorem base4_of_base3 (H : DeepSixSmall) (h14 : SortFamBound 2 3 14) : SortFamBound 2 4 20 := by
  simpa using deepSix_from_width3 H h14 4 (by omega)

/-- **OPEN (finite).** `BlockSix 2` at residual width `2` only: a width-4 family with `N ≤ 19`
restricts to a width-2 family with at least `12` fewer classes. -/
def BlockSix2At2 : Prop :=
  ∀ S : Finset (BF (2 * (2 + 2))), TwoFam (2 + 2) S → N S + 5 ≤ 6 * (2 + 2) →
    ∃ S' : Finset (BF (2 * 2)), TwoFam 2 S' ∧ N S' + 6 * 2 ≤ N S

theorem blockSix2At2_of_blockSix2 (H : BlockSix 2) : BlockSix2At2 := H 2 (by omega)

theorem base4_of_blockSix2At2 (H : BlockSix2At2) : SortFamBound 2 4 20 := by
  have h := twoKeyN_iff.mpr (show TwoKeyN (2 + 2) 20 from fun S hS hW => by
    by_contra hc
    obtain ⟨S', hF', hN'⟩ := H S ⟨hS, hW⟩ (by omega)
    have := twoKeyN_iff.mp (sortFamBound_two_4w (le_refl 2)) S' hF'.1 hF'.2
    omega)
  simpa using h

/-- Three-key separation at every width from `DeepSixSmall` and the width-4 base. -/
theorem strictSeparation_three_of_deepSix4 (H : DeepSixSmall) (h20 : SortFamBound 2 4 20)
    {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_three_of_sixMinusFour (deepSix_from_width4 H h20) (by omega)

theorem strictSeparation_three_of_deepSix_block (H : DeepSixSmall) (hB : BlockSix2At2)
    {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_deepSix4 H (base4_of_blockSix2At2 hB) hW

end SortVsCheck

#print axioms SortVsCheck.deepSix_from_width4
#print axioms SortVsCheck.strictSeparation_three_of_deepSix4
#print axioms SortVsCheck.strictSeparation_three_of_deepSix_block
