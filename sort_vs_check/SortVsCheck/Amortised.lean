module

public import SortVsCheck.BlockSplitGen
public import SortVsCheck.DeepSix

/-!
# Amortised candidates after the block refutations

Every refutation of an unrestricted per-tie or per-block statement held so far (`blockTen4`,
`hid5`, `astraFourFive`, `deepFive4`, `topFour3`) is far from optimal size: hiding a level costs
about 15 gates (`hidCirc`, 15w − 19), against 7 per level in the standard design. So the
surviving statements carry an *excess* bound `N S ≤ 6m − 4 + E`.

* `TopSixNear E` (OPEN): width `m = w + 2 ≥ 4`, `N S ≤ 6m − 4 + E` ⇒ some top tie loses `≥ 6`.
  Data (exact, `interiorloss`, 5446 circuits): circuits of width `≥ 4` whose best top tie loses
  `< 6` have excess `≥ 8` (width 4) and `≥ 29` (width 5); none at width `≥ 6`. So data are
  consistent with `TopSixNear 7`. `TopSixNear 0`'s instance used below needs only `N ≤ 6m − 5`.
* PROVED `sixMinusFour_of_topSixSmall : TopSixSmall → BlockSix2At2 → ∀ m ≥ 4, 6m − 4`, where
  `TopSixSmall` is the `N ≤ 6m − 5` case (implied by `TopSixNear E` for every `E`).
* `SumSingleSix` (OPEN, no implication proved): the best single-tie losses summed over all levels
  are `≥ 6m − 4`. Data: holds on all 5446 circuits, tight on `astraFourFive` (`4 × 5 = 20`). It
  bounds `N` only together with a disjointness statement (lost sets of different levels).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- **OPEN.** Near-optimal families (excess `≤ E`) have a top tie losing at least six. -/
def TopSixNear (E : ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → N S + 4 ≤ 6 * (w + 2) + E →
      ∃ c : Bool, N (S.image (precomp (embIns (w + 1) c 0))) + 6 ≤ N S

/-- **OPEN.** The counterexample-size case. -/
def TopSixSmall : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → N S + 5 ≤ 6 * (w + 2) →
      ∃ c : Bool, N (S.image (precomp (embIns (w + 1) c 0))) + 6 ≤ N S

theorem topSixSmall_of_near (E : ℕ) (H : TopSixNear E) : TopSixSmall :=
  fun w hw S hS hW h => H w hw S hS hW (by omega)

theorem topSixSmall_step (H : TopSixSmall) {w : ℕ} (hw : 2 ≤ w)
    (hb : SortFamBound 2 (w + 1) (6 * (w + 1) - 4)) : SortFamBound 2 (w + 2) (6 * (w + 2) - 4) := by
  refine twoKeyN_iff.mpr fun S hS hW => ?_
  by_contra hc
  obtain ⟨c, h⟩ := H w hw S hS hW (by omega)
  have hR := sort2_embIns_wires c (0 : Fin (w + 2)) hW
  have := twoKeyN_iff.mp hb _ (sl_cmp _ (embIns_atom _ _ _) hS) hR
  omega

/-- `TopSixSmall` and the finite width-4 statement `BlockSix2At2` give `6m − 4` for `m ≥ 4`. -/
theorem sixMinusFour_of_topSixSmall (H : TopSixSmall) (hB : BlockSix2At2) :
    ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 4) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using base4_of_blockSix2At2 hB
  | succ m hm ih =>
    obtain ⟨w, rfl⟩ : ∃ w, m = w + 1 := ⟨m - 1, by omega⟩
    exact topSixSmall_step H (w := w) (by omega) ih

theorem strictSeparation_three_of_topSixSmall (H : TopSixSmall) (hB : BlockSix2At2) {W : ℕ}
    (hW : 1 ≤ W) : StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_three_of_sixMinusFour (sixMinusFour_of_topSixSmall H hB) (by omega)

/-- **OPEN (data-supported, no implication).** Summed best single-tie losses. -/
def SumSingleSix : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 2))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    6 * (w + 2) - 4 ≤ ∑ j : Fin (w + 2),
      max (N S - N (S.image (precomp (embIns (w + 1) false j))))
        (N S - N (S.image (precomp (embIns (w + 1) true j))))

end SortVsCheck

#print axioms SortVsCheck.sixMinusFour_of_topSixSmall
#print axioms SortVsCheck.strictSeparation_three_of_topSixSmall
