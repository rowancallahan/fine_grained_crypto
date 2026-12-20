module

public import SortVsCheck.O2Threshold

/-!
# O2 at one value of `B` per width

The width iteration feeds the residual bound only `B = 8m − 4` at low width `m = w+1 ≥ 4`.
`TightO2At w B` is `TightO2 w` at that single `B`; `MuxResidualLowerAt w B extra` is the
matching residual bound. Either suffices for `StrictSeparation 3 W` at every `W`.

A second sufficient premise is a two-key family bound: the winner pattern loses `2m`
(`patternWinner_full_loss`) and leaves a two-key sorter, so `SortFamBound 2 m L` gives `L + 2m`
classes in every double-zero residual. `L = 6m − 2` is enough at `B = 8m − 4`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- `TightO2 w` at one value `B`. -/
def TightO2At (w B : ℕ) : Prop :=
  SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        let T := twoTopZeroW S i j
        let one := N (T.image (precomp (upd (pos k 0) true)))
        N T = B + 1 →
        N (T.image (precomp (upd (pos k 0) false))) = B →
        Mask.Masked (pos k 0) false T →
        4 * (w + 1) ≤ one → one + (w + 1) ≤ B →
        6 * (w + 1) ≤ B + 2 → False

/-- The residual bound at one value `B`. -/
def MuxResidualLowerAt (w B extra : ℕ) : Prop :=
  SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j : Fin 3, i ≠ j → B + extra ≤ N (twoTopZeroW S i j)

theorem muxResidualLowerAt_two_of_tightO2At {w B : ℕ} (hw : 1 ≤ w) (h : TightO2At w B) :
    MuxResidualLowerAt w B 2 := by
  intro hB S F hF hS hW i j hij
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have h1 := (muxResidual_lastTop hB hF hS hW hij hki.symm hkj.symm).1
  by_contra hlt
  have hN : N (twoTopZeroW S i j) = B + 1 := by omega
  obtain ⟨hU, -, -, hM⟩ := muxResidual_tight hB hF hS hW hij hki.symm hkj.symm hN
  obtain ⟨h4, hle⟩ := muxResidual_tight_winner_interval (by omega) hB hF hS hW hij hki.symm hkj.symm hN
  have h6 := twoTopZeroW_six_minus_one (by omega) hF hS hW hij
  exact h hB S F hF hS hW i j k hij hki.symm hkj.symm hN hU hM h4 hle (by omega)

/-- Every double-zero residual has at least `L + 2m` classes, from any two-key bound `L`. -/
theorem twoTopZeroW_twoKey_add {w L : ℕ} (hL : SortFamBound 2 (w + 1) L)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    {i j : Fin 3} (hij : i ≠ j) : L + 2 * (w + 1) ≤ N (twoTopZeroW S i j) := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hkj.symm hij hki.symm
    have hz : ({j, k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hkj.symm]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht]
  have sl := sl_cmp _ (zero_atom {k}) hS
  obtain ⟨d, loss⟩ := patternWinner_full_loss hF k sl (fun p => isWire_cmp _ (zero_atom {k}) (hW p))
  have lo := patternWinner_lower hL hF k d sl (fun p => isWire_cmp _ (zero_atom {k}) (hW p))
  omega

theorem muxResidualLowerAt_of_twoKey {w B extra L : ℕ} (hL : SortFamBound 2 (w + 1) L)
    (h : B + extra ≤ L + 2 * (w + 1)) : MuxResidualLowerAt w B extra := by
  intro _ S F hF hS hW i j hij
  have := twoTopZeroW_twoKey_add hL hF hS hW hij
  omega

/-- The width step with the residual bound at the single value `B`. -/
theorem widthStep_of_muxResidualAt {w extra B : ℕ}
    (hMux : MuxResidualLowerAt w B extra) (hB : SortFamBound 3 (w + 1) B)
    (hSmall : ∀ (S : Finset (BF (3 * (w + 2))))
        (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      (∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) →
      Peel 3 w (6 + extra) S) :
    SortFamBound 3 (w + 2) (B + (6 + extra)) := by
  intro S F hF hS hW
  have hZero (T : Finset (BF (3 * (w + 2))))
      (G : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
      (hG : IsSort (n := 3) (w := w + 2) G) (hT : SL T)
      (hV : ∀ p, IsWire T (fun z => G z p)) (i : Fin 3)
      (hk : N (T.image (precomp (upd (pos i 0) false))) + 3 ≤ N T) :
      B + (6 + extra) ≤ N T := by
    obtain ⟨j, hij, hl⟩ := twoTopZeroW_loss hG hT hV i hk
    have := hMux hB T G hG hT hV i j hij
    omega
  by_cases hk : ∃ (i : Fin 3) (c : Bool),
      N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
  · obtain ⟨i, c, hk⟩ := hk
    cases c
    · exact hZero S F hF hS hW i hk
    · have hd := N_dual S
      have hu := N_image_upd_dual S (pos i 0) true
      simp only [Bool.not_true] at hu
      have hWD : ∀ p, IsWire (S.image dual) (fun z => dualSort F z p) := by
        intro p
        obtain ⟨i', j, rfl⟩ := pos_surjective p
        rw [dualSort_wire]
        exact isWire_dual (hW _)
      have := hZero _ _ hF.dualSort (sl_dual hS) hWD i (by omega)
      omega
  · obtain ⟨T, G, hG, hT, hV, hl⟩ :=
      hSmall S F hF hS hW (fun i c hk' => hk ⟨i, c, hk'⟩)
    have := hB T G hG hT hV
    omega

/-- The residual bound at `B = 8m − 4` for all `m ≥ 4` gives `8W − 4` from width `4` on. -/
theorem sortFamBound_of_muxAt (H : ∀ w, 3 ≤ w → MuxResidualLowerAt w (8 * (w + 1) - 4) 2) :
    ∀ k : ℕ, SortFamBound 3 (4 + k) (28 + 8 * k) := by
  intro k
  induction k with
  | zero => simpa using sortFamBound_three_seven_mul (A := 4) (by omega)
  | succ k ih =>
    have hi : SortFamBound 3 (3 + k + 1) (8 * (3 + k + 1) - 4) := by
      rwa [show 3 + k + 1 = 4 + k by omega, show 8 * (4 + k) - 4 = 28 + 8 * k by omega]
    have hnext := widthStep_of_muxResidualAt (H (3 + k) (by omega)) hi
      (fun _ _ hF hS hW hsmall => peel_eight_of_L8 l8Theta hF hS hW hsmall)
    rwa [show 3 + k + 2 = 4 + (k + 1) by omega,
      show 8 * (3 + k + 1) - 4 + (6 + 2) = 28 + 8 * (k + 1) by omega] at hnext

theorem strictSeparation_three_of_muxAt
    (H : ∀ w, 3 ≤ w → MuxResidualLowerAt w (8 * (w + 1) - 4) 2) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · have hb := sortFamBound_of_muxAt H (W - 4)
    rw [show 4 + (W - 4) = W by omega] at hb
    exact strictSeparation_of_sortFamBound (by omega) hW hb (by omega)

/-- **Per-B form.** O2 only at `B = 8m − 4`, `m = w+1 ≥ 4`, separates three keys at every width. -/
theorem strictSeparation_three_of_tightO2At
    (H : ∀ w, 3 ≤ w → TightO2At w (8 * (w + 1) - 4)) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_muxAt
    (fun w hw => muxResidualLowerAt_two_of_tightO2At (by omega) (H w hw)) hW

/-- **Two-key route.** A two-key family bound `6m − 2` for `m ≥ 4` separates three keys at
every width, with no tightness analysis. -/
theorem strictSeparation_three_of_twoKey_six
    (H : ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 2)) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_muxAt
    (fun w hw => muxResidualLowerAt_of_twoKey (H (w + 1) (by omega)) (by omega)) hW

/-- Unconditional: every double-zero residual at low width `m ≥ 2` has `7m + 1` classes
(the proved `7m` seed plus the last top). -/
theorem twoTopZeroW_seven_add_one {w : ℕ} (hw : 1 ≤ w)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    {i j : Fin 3} (hij : i ≠ j) : 7 * (w + 1) + 1 ≤ N (twoTopZeroW S i j) :=
  muxResidualLower_one w _ (sortFamBound_three_seven_mul (by omega)) S F hF hS hW i j hij

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_tightO2At
#print axioms SortVsCheck.strictSeparation_three_of_twoKey_six
#print axioms SortVsCheck.twoTopZeroW_seven_add_one
