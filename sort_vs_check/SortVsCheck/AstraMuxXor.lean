module

public import SortVsCheck.AstraMuxStep
public import SortVsCheck.Cell33ThinMask

/-!
# The masked last top of the two-top-zero residual, split by mask type

`muxResidual_lastTop` (`AstraMuxStep.lean`) gives `B + 1 ≤ N T` for the residual
`T = twoTopZeroW S i j`, and `B + 2` unless the last top `t = top_k` is masked at `0`.
Here the masked case is split by the type of the mask gate (`masked_split`) and stated in its
sharpest form: fixing `t := 0` loses exactly one class and leaves an optimal family (`N = B`).

* `MuxXorOpen w` (OPEN): an XOR-type mask (`g = t ⊕ h`) is impossible in that situation.
* `MuxAndOpen w` (OPEN): the same for an AND-type mask.
* `muxResidualLower_of_split : MuxAndOpen w → MuxXorOpen w → MuxResidualLower w 2`, hence
  `muxLowerOpen_of_split` and `widthStep_three_eight_of_split`.

Evidence for `MuxXorOpen` at `w = 0` (SAT, `data/core/xor_read_sat.py`): every residual family
with an XOR `t`-reader whose other operand does not depend on `t` has `N ≥ 9 = B + 3`.
-/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- The residual after the third top is also fixed to `0` still contains a sorter family of
width `w + 1`, so it has at least `B` classes. -/
theorem muxResidual_base {w B : ℕ} (hB : SortFamBound 3 (w + 1) B)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B ≤ N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) false))) := by
  let T := twoTopZeroW S i j
  let U := T.image (precomp (upd (pos k 0) false))
  change B ≤ N U
  have hR := univ_erase_pair i j k hjk hij hik
  have hU : U = S.image (precomp (zero (∅ : Finset (Fin 3)))) := by
    have hz : (({j, k} : Finset (Fin 3)).erase j).erase k = ∅ := by
      ext a
      simp
      tauto
    rw [← hz, ← image_zero_upd, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  let e := emb0n 3 (w + 1)
  have hEq : U.image (precomp e) = S.image (precomp e) := by
    rw [hU, Finset.image_image]
    congr 1
    funext f z
    change f (zero ∅ (emb0n 3 (w + 1) z)) = f (emb0n 3 (w + 1) z)
    rw [zero_emb0n]
  have hV : ∀ p, IsWire (S.image (precomp e)) (fun z => lowSort F z p) := by
    intro p
    obtain ⟨r, s, rfl⟩ := pos_surjective p
    rw [lowSort_pos]
    exact isWire_cmp e (emb0n_atom 3 (w + 1)) (hW _)
  have lower := hB _ _ hF.lowSort (sl_cmp e (emb0n_atom 3 (w + 1)) hS) hV
  rw [← hEq] at lower
  exact lower.trans (N_cmp_le e (emb0n_atom 3 (w + 1)) U)

/-- The masked last top with mask operation of type `P`, losing exactly one class, over an
optimal residual, is impossible. -/
def MuxMaskOpen (P : (Bool → Bool → Bool) → Prop) (w : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      MaskedOp P (pos k 0) false (twoTopZeroW S i j) →
      N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) false))) + 1 = N (twoTopZeroW S i j) →
      N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) false))) = B → False

/-- **OPEN.** XOR-masked last top (`g = t ⊕ h`). -/
def MuxXorOpen (w : ℕ) : Prop := MuxMaskOpen XorType w

/-- **OPEN.** AND-masked last top. -/
def MuxAndOpen (w : ℕ) : Prop := MuxMaskOpen AndType w

private theorem third_key' :
    ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

theorem muxResidualLower_of_split {w : ℕ} (HA : MuxAndOpen w) (HX : MuxXorOpen w) :
    MuxResidualLower w 2 := by
  intro B hB S F hF hS hW i j hij
  obtain ⟨k, hki, hkj⟩ := third_key' i j hij
  have hik : i ≠ k := hki.symm
  have hjk : j ≠ k := hkj.symm
  obtain ⟨h1, h2⟩ := muxResidual_lastTop hB hF hS hW hij hik hjk
  have hb := muxResidual_base hB hF hS hW hij hik hjk
  by_cases hM : Mask.Masked (pos k 0) false (twoTopZeroW S i j)
  · have hd := Mask.Masked.drop_one hM
    by_contra hlt
    have e1 : N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) false))) + 1 =
        N (twoTopZeroW S i j) := by omega
    have e2 : N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) false))) = B := by omega
    rcases masked_split hM with ha | hx
    · exact HA B hB S F hF hS hW i j k hij hik hjk ha e1 e2
    · exact HX B hB S F hF hS hW i j k hij hik hjk hx e1 e2
  · exact h2 hM

/-- **Conditional** (open: `MuxAndOpen`, `MuxXorOpen` at every `w`). -/
theorem muxLowerOpen_of_split (HA : ∀ w, MuxAndOpen w) (HX : ∀ w, MuxXorOpen w) :
    MuxLowerOpen :=
  fun w => muxResidualLower_of_split (HA w) (HX w)

/-- **Conditional** (open: `MuxAndOpen`, `MuxXorOpen` at every `w`): the eight-class step. -/
theorem widthStep_three_eight_of_split (HA : ∀ w, MuxAndOpen w) (HX : ∀ w, MuxXorOpen w) :
    WidthStep 3 8 :=
  widthStep_three_eight_of_mux (muxLowerOpen_of_split HA HX)

end SortVsCheck
