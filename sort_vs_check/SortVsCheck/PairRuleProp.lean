module

public import SortVsCheck.AstraRefute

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

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_second
#print axioms SortVsCheck.not_twoKeySecondPairCount
