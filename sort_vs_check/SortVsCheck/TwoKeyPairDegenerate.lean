module

public import SortVsCheck.TwoKeyDegenerate
public import SortVsCheck.PairTie

/-!
# Degenerate gates under a tie of any bit pair

`TwoKeyPairTieSixDegenerate` (OPEN): for every derivation of a two-key sorter family of width
`w + 2 ≥ 3` (and every derivation of its dual) some pair position `j` has six degenerate gates
under `a_j = b_j = 0` (or, on the dual, the tie at `1`). It gives `TwoKeyPairSixFrom1`, hence
three-key separation. Every gate reading `a_j` or `b_j` directly is degenerate under that tie.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- A gate reading `a_j` or `b_j` directly is degenerate under the tie at position `j`. -/
theorem degen_of_pair_reader {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2)))
    (op : ℕ → Bool → Bool → Bool) (i : ℕ) (hg : g i = fun z => op i (U i z) (V i z)) (r : Fin 2)
    (hU : U i = fun z => z (pos r j)) : Degen (embAt w j) g U V i :=
  degen_of_const_input _ g U V op i hg ⟨false, by rw [hU]; funext y; simp [precomp, embAt]⟩

/-- **REFUTED (table level):** `CircTest.astraFive_tables` (AstraFive.lean) is a 224-gate width-3 sorter losing exactly five classes under all six ties; the transfer from tables to `N` is by hand. Kept for reference; do not use. (It implies `TwoKeyPairSixFrom1`.) -/
def TwoKeyPairTieSixDegenerate : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
      ∃ j : Fin (w + 2),
        (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k ∧ Degen (embAt w j) g U V i) ∨
          (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k' ∧ Degen (embAt w j) g' U' V' i)

theorem twoKeyPairSixFrom1_of_degenerate (H : TwoKeyPairTieSixDegenerate) : TwoKeyPairSixFrom1 := by
  intro w hw S hS hW
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  obtain ⟨k', g', op', U', V', D'⟩ := exists_der (sl_dual hS)
  obtain ⟨j, h⟩ := H w hw S hS hW k g op U V D k' g' op' U' V' D'
  refine ⟨j, ?_⟩
  rcases h with ⟨I, hI6, hI⟩ | ⟨I, hI6, hI⟩
  · have := degenerate_drop (embAt w j) (embAt_atom w j) D I hI
    exact Or.inl (by omega)
  · have := degenerate_drop (embAt w j) (embAt_atom w j) D' I hI
    have hd := N_dual S
    exact Or.inr (by omega)

theorem strictSeparation_three_of_pairDegenerate (H : TwoKeyPairTieSixDegenerate) {W : ℕ}
    (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_pairSix (twoKeyPairSixFrom1_of_degenerate H) hW

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_pairDegenerate
