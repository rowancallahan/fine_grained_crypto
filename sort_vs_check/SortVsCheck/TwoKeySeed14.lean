module

public import SortVsCheck.MinCex

/-!
# The width-3 seed `SortFamBound 2 3 14` from two width-2/width-3 statements

* `TwoKeyBase9` (OPEN, solver-exact): two 2-bit keys need `9` classes (proved: `8`, `sort22_N8`).
* `PairFiveAt3` (OPEN): every width-3 sorter family with `N ≤ 13` has a tie (some pair, some value)
  losing at least `5` classes. Weaker than the refuted `TwoKeyPairSixFrom1` (loss 6) at width 3,
  and consistent with Astra's 224-gate family (loss exactly 5 at all six ties).

`seed14_of_base9` : the two together give `piece_seed14`.
`seed14_frame` : under `TwoKeyBase9` alone, a width-3 counterexample has `N = 13`, both top ties
lose exactly `4`, and every tie loses at most `4` (its residual is a width-2 sorter family with
exactly `9` classes at the top, at least `9` elsewhere).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- **OPEN.** Sorting two 2-bit keys needs nine classes (solver-exact; `8` is `sort22_N8`). -/
def TwoKeyBase9 : Prop := SortFamBound 2 2 9

/-- **OPEN.** Some tie of a small width-3 sorter family loses five classes. -/
def PairFiveAt3 : Prop :=
  ∀ S : Finset (BF (2 * (1 + 2))), SL S → (∀ p, IsWire S (fun z => sort2 (1 + 2) z p)) →
    N S ≤ 13 → ∃ j : Fin (1 + 2),
      N (S.image (precomp (embAt 1 j))) + 5 ≤ N S ∨
        N ((S.image dual).image (precomp (embAt 1 j))) + 5 ≤ N S

theorem seed14_of_base9 (h9 : TwoKeyBase9) (h5 : PairFiveAt3) : SortFamBound 2 3 14 := by
  rw [twoKeyN_iff]
  intro S hS hW
  by_contra hlt
  obtain ⟨j, h | h⟩ := h5 S hS hW (by omega)
  · obtain ⟨s0, w0⟩ := tie0_fam j hS hW
    have := twoKeyN_iff.mp h9 _ s0 w0
    omega
  · obtain ⟨s1, w1⟩ := tie1_fam j hS hW
    have := twoKeyN_iff.mp h9 _ s1 w1
    omega

/-- **Frame under `TwoKeyBase9`.** A width-3 sorter family with `N ≤ 13` has `N = 13`, both top
ties lose exactly `4`, and every tie loses at most `4`. -/
theorem seed14_frame (h9 : TwoKeyBase9) {S : Finset (BF (2 * (1 + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (1 + 2) z p)) (hN : N S ≤ 13) :
    N S = 13 ∧ N (S.image (precomp (embAt 1 0))) = 9 ∧
      N ((S.image dual).image (precomp (embAt 1 0))) = 9 ∧
      ∀ j : Fin (1 + 2), N S ≤ N (S.image (precomp (embAt 1 j))) + 4 ∧
        N S ≤ N ((S.image dual).image (precomp (embAt 1 j))) + 4 := by
  have b0 : ∀ j : Fin (1 + 2), 9 ≤ N (S.image (precomp (embAt 1 j))) := fun j => by
    obtain ⟨s0, w0⟩ := tie0_fam j hS hW; exact twoKeyN_iff.mp h9 _ s0 w0
  have b1 : ∀ j : Fin (1 + 2), 9 ≤ N ((S.image dual).image (precomp (embAt 1 j))) := fun j => by
    obtain ⟨s1, w1⟩ := tie1_fam j hS hW; exact twoKeyN_iff.mp h9 _ s1 w1
  obtain ⟨t0, t1⟩ := top_loss_ge_four hS hW
  have := b0 0; have := b1 0
  refine ⟨by omega, by omega, by omega, fun j => ⟨?_, ?_⟩⟩
  · have := b0 j; omega
  · have := b1 j; omega

end SortVsCheck

#print axioms SortVsCheck.seed14_of_base9
#print axioms SortVsCheck.seed14_frame
