module

public import SortVsCheck.DeepSix
public import SortVsCheck.TwoKeySeed14

/-!
# The three open statements, and DeepSix split into A and C

1. `strictSeparation_three_of_deep_pair_base9`: `DeepSixSmall → PairFiveAt3 → TwoKeyBase9 →`
   three-key separation at every width (chain `seed14_of_base9` → `base4_of_base3` →
   `strictSeparation_three_of_deepSix4`). `PairFiveAt3` fits as stated.
2. Pieces of DeepSix at deep levels `j ≥ 2` (width `≥ 4`), ties as in `SixthSplit`:
   * `DeepA` (OPEN): at every deep level some tie loses `≥ 5` (S2 at depth), and a tie losing
     exactly 5 loses only S4-type gates (S4 at depth), in every derivation of `S` or its dual.
   * `DeepC` (OPEN): some deep level `j` at which every tie losing `≥ 5` loses a gate that is not
     of S4 type (the sixth class, the carrier).
   * `deepSix_of_A_C`: `DeepA → DeepC → DeepSix` (PROVED).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- **The reduction to three open statements.** -/
theorem strictSeparation_three_of_deep_pair_base9 (H : DeepSixSmall) (h5 : PairFiveAt3)
    (h9 : TwoKeyBase9) {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_deepSix4 H (base4_of_base3 H (seed14_of_base9 h9 h5)) hW

/-- **OPEN (DeepA).** Five, typed, at every deep level. -/
def DeepA : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → ∀ j : Fin (w + 2), 2 ≤ j.val →
    (N (S.image (precomp (embAt w j))) + 5 ≤ N S ∨
      N ((S.image dual).image (precomp (embAt w j))) + 5 ≤ N S) ∧
    ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der T k g op U V → N (T.image (precomp (embAt w j))) + 5 = N T →
      ∀ i < k, lostGate (embAt w j) g i → S4Type j g U V i

/-- **OPEN (DeepC).** Some deep level where every tie losing `≥ 5` loses a non-S4-type gate. -/
def DeepC : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∃ j : Fin (w + 2), 2 ≤ j.val ∧
      ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 2))), Der T k g op U V →
        N (T.image (precomp (embAt w j))) + 5 ≤ N T →
        ∃ i < k, lostGate (embAt w j) g i ∧ ¬ S4Type j g U V i

/-- **`DeepA → DeepC → DeepSix`.** -/
theorem deepSix_of_A_C (hA : DeepA) (hC : DeepC) : DeepSix := by
  intro w hw S hS
  obtain ⟨j, hj, hc⟩ := hC w hw S hS
  obtain ⟨hfive, htyped⟩ := hA w hw S hS j hj
  refine ⟨j, hj, ?_⟩
  -- the tie supplied by the five, as a family `T` with `N T = N S`
  have key : ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      N (T.image (precomp (embAt w j))) + 5 ≤ N T → N (T.image (precomp (embAt w j))) + 6 ≤ N T := by
    intro T hT h5
    have hTf : SL T := by rcases hT with rfl | rfl; exact hS.1; exact sl_dual hS.1
    obtain ⟨k, g, op, U, V, D⟩ := exists_der hTf
    by_contra h6
    obtain ⟨i, hi, hl, hn⟩ := hc T hT k g op U V D h5
    exact hn (htyped T hT k g op U V D (by omega) i hi hl)
  rcases hfive with h | h
  · exact Or.inl (key S (Or.inl rfl) h)
  · have := key (S.image dual) (Or.inr rfl) (by rw [N_dual]; exact h)
    rw [N_dual] at this
    exact Or.inr this

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_deep_pair_base9
#print axioms SortVsCheck.deepSix_of_A_C
