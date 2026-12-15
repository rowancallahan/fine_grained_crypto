module

public import SortVsCheck.Cell33FourBridge

/-! # Width steps from the two-top-zero residual -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Fix the top bits of keys `i` and `j` to zero. The representation keeps the original
input type, with both fixed coordinates ignored by every restricted function. -/
noncomputable def twoTopZeroW {w : ℕ} (S : Finset (BF (3 * (w + 2)))) (i j : Fin 3) :
    Finset (BF (3 * (w + 2))) :=
  (S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos j 0) false))

/-- A zero fixing that loses three classes can be followed by another, on a distinct
top bit, that loses at least three more. -/
theorem twoTopZeroW_loss {w : ℕ} {S : Finset (BF (3 * (w + 2)))}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (i : Fin 3) (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) :
    ∃ j : Fin 3, i ≠ j ∧ N (twoTopZeroW S i j) + 6 ≤ N S := by
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hia : i ≠ a := by
    intro h
    have ha : a ∈ (Finset.univ : Finset (Fin 3)).erase i := by rw [hR]; simp
    exact (Finset.mem_erase.mp ha).1 h.symm
  have hib : i ≠ b := by
    intro h
    have hb : b ∈ (Finset.univ : Finset (Fin 3)).erase i := by rw [hR]; simp
    exact (Finset.mem_erase.mp hb).1 h.symm
  obtain ⟨hm, hM, hex, _, _⟩ := two_data (w := w) hF hS hW hab hR
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have hS₂ := sl_cmp _ (upd_atom (pos i 0) false) hS
  obtain ⟨g, t, t', hg, hgT, hgP, hrel, hgc⟩ := last_two5_first hS₂ hex
  have h3 := three_le_card_KSet hxy hm hM hgP
  have ht : t = pos a 0 ∨ t = pos b 0 := hrel.imp And.left And.left
  have hl := lemma_K hxy ht hg hgT hgP (hgc false)
  rcases ht with rfl | rfl
  · refine ⟨a, hia, ?_⟩
    unfold twoTopZeroW
    omega
  · refine ⟨b, hib, ?_⟩
    unfold twoTopZeroW
    omega

/-- A lower bound for every double-zero residual at width `w+2`, in terms of
any lower bound `B` at width `w+1`. -/
def MuxResidualLower (w extra : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j : Fin 3, i ≠ j → B + extra ≤ N (twoTopZeroW S i j)

/-- The open two-top-zero target for the eight-class width step. -/
def MuxLowerOpen : Prop := ∀ w, MuxResidualLower w 2

/-- The separate small-loss premise for an eventual nine-class width step.
The threshold is measured in `w` when the input keys have width `w+2`. -/
def L9SmallFrom (w₀ : ℕ) : Prop :=
  ∀ w : ℕ, w₀ ≤ w →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      (∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) →
      Peel 3 w 9 S

/-- Use the residual bound in the branch where a single fixing loses at least three
classes. The other branch is supplied by the corresponding small-loss peel. -/
theorem widthStep_of_muxResidual {w extra B : ℕ}
    (hMux : MuxResidualLower w extra) (hB : SortFamBound 3 (w + 1) B)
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
    have := hMux B hB T G hG hT hV i j hij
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

/-- The two-top-zero residual bound `B+2` gives the eight-class step with the
already-proved small-loss peel. -/
theorem widthStep_three_eight_of_mux (H : MuxLowerOpen) : WidthStep 3 8 := by
  intro u B hu hB
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
  exact widthStep_of_muxResidual (H w) hB
    (fun _ _ hF hS hW hsmall => peel_eight_of_L8 l8Theta hF hS hW hsmall)

/-- Iterating the eventual width step starts at width `w₀+1`, with either
premise available from that step by taking the maximum of their thresholds. -/
theorem sortFamBound_nine_from_mux {wMux wSmall B : ℕ}
    (hMux : ∀ w, wMux ≤ w → MuxResidualLower w 3) (hSmall : L9SmallFrom wSmall)
    (hB : SortFamBound 3 (max wMux wSmall + 1) B) :
    ∀ k : ℕ, SortFamBound 3 (max wMux wSmall + 1 + k) (B + 9 * k) := by
  intro k
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    let w := max wMux wSmall + k
    have hwm : wMux ≤ w := (le_max_left _ _).trans (Nat.le_add_right _ _)
    have hws : wSmall ≤ w := (le_max_right _ _).trans (Nat.le_add_right _ _)
    have hi : SortFamBound 3 (w + 1) (B + 9 * k) := by
      simpa [w, Nat.add_right_comm] using ih
    have hnext := widthStep_of_muxResidual (hMux w hwm) hi (hSmall w hws)
    have hw : w + 2 = max wMux wSmall + 1 + (k + 1) := by dsimp [w]; omega
    have hcost : B + 9 * k + (6 + 3) = B + 9 * (k + 1) := by omega
    rw [hw, hcost] at hnext
    exact hnext

/-- An explicit catch-up threshold against the bound `8 * width - 4`.
The seed may be any bound available at the first width where both premises apply. -/
theorem sortFamBound_nine_catchUp {wMux wSmall B W : ℕ}
    (hMux : ∀ w, wMux ≤ w → MuxResidualLower w 3) (hSmall : L9SmallFrom wSmall)
    (hB : SortFamBound 3 (max wMux wSmall + 1) B)
    (hW : max wMux wSmall + 1 + (8 * (max wMux wSmall + 1) - 4 - B) ≤ W) :
    SortFamBound 3 W (8 * W - 4) := by
  let A := max wMux wSmall + 1
  change A + (8 * A - 4 - B) ≤ W at hW
  let k := W - A
  have hk : A + k = W := by omega
  have h := sortFamBound_nine_from_mux hMux hSmall hB k
  change SortFamBound 3 (A + k) (B + 9 * k) at h
  rw [hk] at h
  intro S F hF hS hW
  exact (show 8 * W - 4 ≤ B + 9 * k by omega).trans (h S F hF hS hW)

/-- The unconditional seven-class step provides the seed `7*A-1` at
`A = max wMux wSmall + 1`. This gives catch-up at `A + (A-3)`. -/
theorem sortFamBound_nine_catchUp_seven {wMux wSmall W : ℕ}
    (hMux : ∀ w, wMux ≤ w → MuxResidualLower w 3) (hSmall : L9SmallFrom wSmall)
    (hW : let A := max wMux wSmall + 1; A + (A - 3) ≤ W) :
    SortFamBound 3 W (8 * W - 4) := by
  let k := max wMux wSmall
  have h1 : SortFamBound 3 1 6 := sortFamBound_general (by decide) 1 (by decide)
  have h7 := sortFamBound_add widthStep_three_seven (by decide) h1 k
  have hB : SortFamBound 3 (k + 1) (7 * (k + 1) - 1) := by
    rwa [show 7 * (k + 1) - 1 = 6 + k * 7 by omega, Nat.add_comm k 1]
  apply sortFamBound_nine_catchUp hMux hSmall hB
  change k + 1 + (8 * (k + 1) - 4 - (7 * (k + 1) - 1)) ≤ W
  change k + 1 + (k + 1 - 3) ≤ W at hW
  omega

private theorem third_key :
    ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

/-- The third top still costs at least one class after the first two zero fixings.
The available masking dichotomy gives two classes when that last top is unmasked. -/
theorem muxResidual_lastTop {w B : ℕ} (hB : SortFamBound 3 (w + 1) B)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let T := twoTopZeroW S i j
    B + 1 ≤ N T ∧ (¬Mask.Masked (pos k 0) false T → B + 2 ≤ N T) := by
  let T := twoTopZeroW S i j
  let U := T.image (precomp (upd (pos k 0) false))
  change B + 1 ≤ N T ∧ (¬Mask.Masked (pos k 0) false T → B + 2 ≤ N T)
  have hR := univ_erase_pair i j k hjk hij hik
  obtain ⟨_, _, _, _, hex⟩ := two_data hF hS hW hjk hR
  have hT : SL T := sl_cmp _ (upd_atom (pos j 0) false) (sl_cmp _ (upd_atom (pos i 0) false) hS)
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
  have hBU := lower.trans (N_cmp_le e (emb0n_atom 3 (w + 1)) U)
  have hd := Mask.drop_one hT (pos k 0) false hex
  refine ⟨by change N U + 1 ≤ N T at hd; omega, fun hn => ?_⟩
  rcases Mask.masking_dichotomy hT (pos k 0) false hex with hs | hm
  · change N U + 2 ≤ N T at hs
    omega
  · exact (hn hm).elim

/-- The general residual is already known to contain one class beyond the previous sorter bound. -/
theorem muxResidualLower_one (w : ℕ) : MuxResidualLower w 1 := by
  intro B hB S F hF hS hW i j hij
  obtain ⟨k, hki, hkj⟩ := third_key i j hij
  exact (muxResidual_lastTop hB hF hS hW hij hki.symm hkj.symm).1

end SortVsCheck
