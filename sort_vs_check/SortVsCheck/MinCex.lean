module

public import SortVsCheck.PairReaders
public import SortVsCheck.InteriorSix

/-!
# The minimal-counterexample frame for `6m − 4`

Suppose `6m − 4` fails at width `w + 2` but holds at width `w + 1` (a minimal counterexample).
Then every tie, at every pair and both values, loses at most five classes. With the proved lower
bounds this pins every loss into a short interval:
* every pair `j`, both values: loss ∈ [2, 5] (`pairReaders_two` + Lemma D);
* the top pair, both values: loss ∈ [4, 5] (`step4`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Width `w + 2` violates `6m − 4`: some sorter family has at most `6(w+2) − 5` classes. -/
def Cex (w : ℕ) (S : Finset (BF (2 * (w + 2)))) : Prop :=
  SL S ∧ (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) ∧ N S + 5 ≤ 6 * (w + 2)

/-- The tie-`0` residual of a sorter family is a sorter family. -/
theorem tie0_fam {w : ℕ} (j : Fin (w + 2)) {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    SL (S.image (precomp (embAt w j))) ∧
      ∀ p, IsWire (S.image (precomp (embAt w j))) (fun z => sort2 (w + 1) z p) :=
  ⟨sl_cmp _ (embAt_atom w j) hS, sort2_embAt_wires j hW⟩

/-- The tie-`1` residual (via the dual family) of a sorter family is a sorter family. -/
theorem tie1_fam {w : ℕ} (j : Fin (w + 2)) {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    SL ((S.image dual).image (precomp (embAt w j))) ∧
      ∀ p, IsWire ((S.image dual).image (precomp (embAt w j))) (fun z => sort2 (w + 1) z p) :=
  tie0_fam j (sl_dual hS) (sort2_dual_wires hW)

/-- **Minimality ⇒ every tie loses at most five.** If width `w + 1` satisfies `6m − 4` and `S` is a
counterexample at width `w + 2`, then both ties at every pair lose `≤ 5` classes. -/
theorem cex_loss_le_five {w : ℕ} (hmin : SortFamBound 2 (w + 1) (6 * (w + 1) - 4))
    {S : Finset (BF (2 * (w + 2)))} (hc : Cex w S) (j : Fin (w + 2)) :
    N S < N (S.image (precomp (embAt w j))) + 6 ∧
      N S < N ((S.image dual).image (precomp (embAt w j))) + 6 := by
  obtain ⟨hS, hW, hN⟩ := hc
  obtain ⟨s0, w0⟩ := tie0_fam j hS hW
  obtain ⟨s1, w1⟩ := tie1_fam j hS hW
  have a := twoKeyN_iff.mp hmin _ s0 w0
  have b := twoKeyN_iff.mp hmin _ s1 w1
  omega

/-- **Every pair loses at least two**, both values (two readers, Lemma D). -/
theorem loss_ge_two {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) (j : Fin (w + 2)) :
    N (S.image (precomp (embAt w j))) + 2 ≤ N S ∧
      N ((S.image dual).image (precomp (embAt w j))) + 2 ≤ N S := by
  constructor
  · obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
    obtain ⟨I, hI, hI'⟩ := localDegen_two D hW j
    have := lemmaD_local j D I hI'
    omega
  · obtain ⟨k, g, op, U, V, D⟩ := exists_der (sl_dual hS)
    obtain ⟨I, hI, hI'⟩ := localDegen_two D (sort2_dual_wires hW) j
    have := lemmaD_local j D I hI'
    have hd := N_dual S
    omega

/-- **Top pair loses at least four**, both values (`step4`, and `step4` on the dual). -/
theorem top_loss_ge_four {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    N (S.image (precomp (embAt w 0))) + 4 ≤ N S ∧
      N ((S.image dual).image (precomp (embAt w 0))) + 4 ≤ N S := by
  rw [embAt_zero]
  refine ⟨step4 hS hW, ?_⟩
  have := step4 (sl_dual hS) (sort2_dual_wires hW)
  have hd := N_dual S
  omega

/-- **The frame.** In a minimal counterexample every loss is in `[2, 5]`, and in `[4, 5]` at the top. -/
theorem minCex_frame {w : ℕ} (hmin : SortFamBound 2 (w + 1) (6 * (w + 1) - 4))
    {S : Finset (BF (2 * (w + 2)))} (hc : Cex w S) :
    (∀ j : Fin (w + 2),
      N (S.image (precomp (embAt w j))) + 2 ≤ N S ∧ N S < N (S.image (precomp (embAt w j))) + 6 ∧
      N ((S.image dual).image (precomp (embAt w j))) + 2 ≤ N S ∧
      N S < N ((S.image dual).image (precomp (embAt w j))) + 6) ∧
    N (S.image (precomp (embAt w 0))) + 4 ≤ N S ∧
      N ((S.image dual).image (precomp (embAt w 0))) + 4 ≤ N S := by
  refine ⟨fun j => ?_, top_loss_ge_four hc.1 hc.2.1⟩
  have h1 := cex_loss_le_five hmin hc j
  have h2 := loss_ge_two hc.1 hc.2.1 j
  exact ⟨h2.1, h1.1, h2.2, h1.2⟩

/-- **Minimal-counterexample form of the one lemma.** If no minimal counterexample exists at any
width `w + 2 ≥ 3` (i.e. the frame is contradictory), then `6m − 4` holds for all `m ≥ 2`. -/
def NoMinCex : Prop :=
  ∀ w : ℕ, 1 ≤ w → SortFamBound 2 (w + 1) (6 * (w + 1) - 4) →
    ∀ S : Finset (BF (2 * (w + 2))), ¬ Cex w S

theorem noMinCex_step (H : NoMinCex) {w : ℕ} (hw : 1 ≤ w)
    (hmin : SortFamBound 2 (w + 1) (6 * (w + 1) - 4)) :
    SortFamBound 2 (w + 2) (6 * (w + 2) - 4) := by
  refine twoKeyN_iff.mpr fun S hS hW => ?_
  by_contra hlt
  exact H w hw hmin S ⟨hS, hW, by omega⟩

theorem sixMinusFour_of_noMinCex (H : NoMinCex) :
    ∀ k, SortFamBound 2 (k + 2) (6 * (k + 2) - 4)
  | 0 => sortFamBound_mono (sortFamBound_two_4w (le_refl 2)) (by omega)
  | k + 1 => noMinCex_step H (w := k + 1) (by omega) (sixMinusFour_of_noMinCex H k)

/-- `NoMinCex` gives three-key separation. -/
theorem strictSeparation_three_of_noMinCex (H : NoMinCex) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_three_of_sixMinusFour
      (fun m hm => by
        have := sixMinusFour_of_noMinCex H (m - 2)
        rwa [show m - 2 + 2 = m by omega] at this) (by omega : 4 ≤ W)

end SortVsCheck

#print axioms SortVsCheck.minCex_frame
#print axioms SortVsCheck.strictSeparation_three_of_noMinCex
