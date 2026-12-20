module

public import SortVsCheck.CoreAnd
public import SortVsCheck.AstraWinner

/-!
# O2 as one named statement

`twoTopZeroW_six_minus_one` gives `6m - 1` classes in every double-zero residual
(low width `m = w+1 ≥ 2`).  This settles the `+2` target only when `B ≤ 6m - 3`.
Every bound `B` proved so far at width `m` exceeds that (`7m - 1` from the `+7` step).

`TightO2 w` is the remaining gap. It carries as hypotheses every proved consequence
of the tight count `N T = B + 1`:
- the zero slice is exact;
- the last top is masked;
- the one slice lies in `[4m, B - m]`;
- `B ≥ 6m - 2`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Small range: the unconditional `6m - 1` bound gives `+2` when `B ≤ 6m - 3`. -/
theorem muxResidual_two_of_small {w B : ℕ} (hw : 1 ≤ w) (hBs : B + 3 ≤ 6 * (w + 1))
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) {i j : Fin 3} (hij : i ≠ j) :
    B + 2 ≤ N (twoTopZeroW S i j) := by
  have := twoTopZeroW_six_minus_one (by omega) hF hS hW hij
  omega

/-- O2: no tight double-zero residual exists, given every proved consequence of tightness. -/
def TightO2 (w : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound 3 (w + 1) B →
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

theorem muxResidualLower_two_of_tightO2 {w : ℕ} (hw : 1 ≤ w) (h : TightO2 w) :
    MuxResidualLower w 2 := by
  intro B hB S F hF hS hW i j hij
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have h1 := (muxResidual_lastTop hB hF hS hW hij hki.symm hkj.symm).1
  by_contra hlt
  have hN : N (twoTopZeroW S i j) = B + 1 := by omega
  obtain ⟨hU, -, -, hM⟩ := muxResidual_tight hB hF hS hW hij hki.symm hkj.symm hN
  obtain ⟨h4, hle⟩ := muxResidual_tight_winner_interval (by omega) hB hF hS hW hij hki.symm hkj.symm hN
  have h6 := twoTopZeroW_six_minus_one (by omega) hF hS hW hij
  exact h B hB S F hF hS hW i j k hij hki.symm hkj.symm hN hU hM h4 hle (by omega)

end SortVsCheck
