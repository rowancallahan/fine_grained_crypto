module

public import SortVsCheck.CoreO2
public import SortVsCheck.Cell32Fourteen

/-!
# Threshold form of the top-side crux (O2 from a width on)

`TightO2From w₀` asks for `TightO2 w` only from `w₀` on (low width `m = w+1 ≥ w₀+1`).
It gives the eight-class width step from width `w₀+1` on. The seed is the proved
`7·A` bound at `A = w₀+1` (`B(3,2) = 14`, then `+7` per bit), so the result is
`SortFamBound 3 W (8W − (w₀+1))` for `W ≥ w₀+1`.

Against the checker `8W − 5` this separates exactly when `w₀+1 ≤ 4`, i.e. `w₀ ≤ 3`,
which is low width `m ≥ 4`: the threshold of Astra's two-key facts. The slope 8 alone never
recovers a larger deficit; `strictSeparation_three_of_tightO2From_seed` takes any one-time
gain as an explicit seed.

Open Props appear only as hypotheses.
-/

@[expose] public section
namespace SortVsCheck

/-- O2 from a threshold on: `TightO2 w` for every `w ≥ w₀` (low width `m = w+1`). -/
def TightO2From (w₀ : ℕ) : Prop := ∀ w, w₀ ≤ w → TightO2 w

/-- Proved seed: `7·A` classes for three `A`-bit keys, `A ≥ 2` (`14` at `A = 2`, then `+7`). -/
theorem sortFamBound_three_seven_mul {A : ℕ} (hA : 2 ≤ A) : SortFamBound 3 A (7 * A) := by
  have h := sortFamBound_add widthStep_three_seven (w := 2) (by omega)
    sortFamBound_three_two_fourteen (A - 2)
  rwa [show 2 + (A - 2) = A by omega, show 14 + (A - 2) * 7 = 7 * A by omega] at h

/-- From any seed `B` at width `w₀+1`, `TightO2From w₀` adds `8` per bit. -/
theorem sortFamBound_of_tightO2From_seed {w₀ B : ℕ} (hw : 1 ≤ w₀) (H : TightO2From w₀)
    (hB : SortFamBound 3 (w₀ + 1) B) :
    ∀ k : ℕ, SortFamBound 3 (w₀ + 1 + k) (B + 8 * k) := by
  intro k
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    have hMux : MuxResidualLower (w₀ + k) 2 :=
      muxResidualLower_two_of_tightO2 (by omega) (H (w₀ + k) (by omega))
    have hi : SortFamBound 3 (w₀ + k + 1) (B + 8 * k) := by
      rwa [show w₀ + k + 1 = w₀ + 1 + k by omega]
    have hnext := widthStep_of_muxResidual hMux hi
      (fun _ _ hF hS hW hsmall => peel_eight_of_L8 l8Theta hF hS hW hsmall)
    rwa [show w₀ + k + 2 = w₀ + 1 + (k + 1) by omega,
      show B + 8 * k + (6 + 2) = B + 8 * (k + 1) by omega] at hnext

/-- **Threshold bound.** `TightO2From w₀` gives `8W − (w₀+1)` for every `W ≥ w₀+1`. -/
theorem sortFamBound_of_tightO2From {w₀ W : ℕ} (hw : 1 ≤ w₀) (H : TightO2From w₀)
    (hW : w₀ + 1 ≤ W) : SortFamBound 3 W (8 * W - (w₀ + 1)) := by
  have h := sortFamBound_of_tightO2From_seed hw H (sortFamBound_three_seven_mul (by omega))
    (W - (w₀ + 1))
  rw [show w₀ + 1 + (W - (w₀ + 1)) = W by omega] at h
  intro S F hF hS hWi
  exact (show 8 * W - (w₀ + 1) ≤ 7 * (w₀ + 1) + 8 * (W - (w₀ + 1)) by omega).trans
    (h S F hF hS hWi)

/-- Any seed beating the checker at the threshold width separates at every larger width:
slope `8` preserves the margin, it never creates one. -/
theorem strictSeparation_three_of_tightO2From_seed {w₀ B : ℕ} (hw : 1 ≤ w₀)
    (H : TightO2From w₀) (hB : SortFamBound 3 (w₀ + 1) B) (hgap : 8 * (w₀ + 1) - 5 < B)
    {W : ℕ} (hW : w₀ + 1 ≤ W) : StrictSeparation 3 W := by
  have h := sortFamBound_of_tightO2From_seed hw H hB (W - (w₀ + 1))
  rw [show w₀ + 1 + (W - (w₀ + 1)) = W by omega] at h
  exact strictSeparation_of_sortFamBound (by omega) (by omega) h (by omega)

/-- The proved `7w` bound already separates at widths `2, 3, 4` (`7w > 8w − 5`). -/
theorem strictSeparation_three_le_four {W : ℕ} (h1 : 1 ≤ W) (h4 : W ≤ 4) :
    StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 2 with h | h
  · obtain rfl : W = 1 := by omega
    exact strictSeparation_one_bit (by omega)
  · exact strictSeparation_of_sortFamBound (by omega) h1 (sortFamBound_three_seven_mul h)
      (by omega)

/-- **Main conditional.** O2 at low width `m ≥ 4` (`TightO2From 3`) gives `8W − 4` from
width `4` on and separation of three keys at every width. -/
theorem sortFamBound_three_of_tightO2From_three (H : TightO2From 3) {W : ℕ} (hW : 4 ≤ W) :
    SortFamBound 3 W (8 * W - 4) :=
  sortFamBound_of_tightO2From (by omega) H hW

theorem strictSeparation_three_of_tightO2From_three (H : TightO2From 3) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_of_sortFamBound (by omega) hW
      (sortFamBound_three_of_tightO2From_three H (by omega)) (by omega)

/-- With threshold `w₀ ≥ 4` the same route needs one extra class at width `w₀+1`
beyond `7(w₀+1)` per unit of `w₀ − 3`; stated as the seed hypothesis. -/
theorem strictSeparation_three_of_tightO2From_gain {w₀ g : ℕ} (hw : 1 ≤ w₀)
    (H : TightO2From w₀) (hB : SortFamBound 3 (w₀ + 1) (7 * (w₀ + 1) + g))
    (hg : w₀ ≤ g + 3) {W : ℕ} (hW : w₀ + 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_tightO2From_seed hw H hB (by omega) hW

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_tightO2From_three
#print axioms SortVsCheck.sortFamBound_of_tightO2From
#print axioms SortVsCheck.strictSeparation_three_of_tightO2From_gain
