module

public import SortVsCheck.AstraRefute
public import SortVsCheck.MinCex

/-!
# A fixed pair rule: the second pair from the top

`TwoKeySecondPairCount` (REFUTED, `not_twoKeySecondPairCount`) is `TwoKeyPairTieCount` with the pair fixed to `j = 1` (second from
the top), the rule that never scores below 6 on any held circuit of width ≥ 3
(`lake exe pairrule`, `data/core/STATUS_longkeys.md`, "Pair choice rule"). It implies
`TwoKeyPairTieCount`, hence three-key separation.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- **REFUTED** (`not_twoKeySecondPairCount`, via Astra's `not_twoKeyPairTieCount`). Kept as stated.
Tying the second pair from the top makes six gates `LocalDegen` (family or dual). -/
def TwoKeySecondPairCount : Prop :=
  ∀ w : ℕ, (hw : 1 ≤ w) → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
        (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k ∧ LocalDegen ⟨1, by omega⟩ g U V i) ∨
          (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k' ∧ LocalDegen ⟨1, by omega⟩ g' U' V' i)

theorem pairCount_of_second (H : TwoKeySecondPairCount) : TwoKeyPairTieCount :=
  fun w hw S hS hW k g op U V D k' g' op' U' V' D' =>
    ⟨⟨1, by omega⟩, H w hw S hS hW k g op U V D k' g' op' U' V' D'⟩

theorem strictSeparation_three_of_second (H : TwoKeySecondPairCount) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_pairCount (pairCount_of_second H) hW

/-- `TwoKeySecondPairCount` is false: it would imply `TwoKeyPairTieCount`, refuted by Astra. -/
theorem not_twoKeySecondPairCount : ¬ TwoKeySecondPairCount :=
  fun h => CircTest.not_twoKeyPairTieCount (pairCount_of_second h)

/-- **OPEN (size-aware interior six).** A two-key sorter family of width `w + 2 ≥ 3` with fewer
than `6(w+2) − 4` classes loses at least six classes under the tie at the second pair (`j = 1`),
for `c = 0` or `c = 1`. Astra's refutations use families far above this size (224 gates at
width 3), so they do not apply. -/
def InteriorSixSmall : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → N S + 5 ≤ 6 * (w + 2) →
    N (S.image (precomp (embAt w 1))) + 6 ≤ N S ∨
      N ((S.image dual).image (precomp (embAt w 1))) + 6 ≤ N S

/-- `InteriorSixSmall` excludes minimal counterexamples. -/
theorem noMinCex_of_interiorSixSmall (H : InteriorSixSmall) : NoMinCex := by
  intro w hw hmin S hc
  have hl := cex_loss_le_five hmin hc 1
  obtain ⟨hS, hW, hN⟩ := hc
  rcases H w hw S hS hW hN with h | h <;> omega

/-- With `InteriorSixSmall` and the width-3 seed, `6m − 4` holds for every `m ≥ 3`. -/
theorem sixMinusFour_of_interiorSixSmall (H : InteriorSixSmall) (h14 : SortFamBound 2 3 14) :
    ∀ m, 3 ≤ m → SortFamBound 2 m (6 * m - 4) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using h14
  | succ m hm ih =>
    obtain ⟨w, rfl⟩ : ∃ w, m = w + 2 := ⟨m - 2, by omega⟩
    exact noMinCex_step (noMinCex_of_interiorSixSmall H) (w := w + 1) (by omega) ih

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_second
#print axioms SortVsCheck.not_twoKeySecondPairCount
#print axioms SortVsCheck.sixMinusFour_of_interiorSixSmall
