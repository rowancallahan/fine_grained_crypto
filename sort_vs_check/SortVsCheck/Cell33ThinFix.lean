module

public import SortVsCheck.Cell33EightRest
public import SortVsCheck.KeyStep

/-!
# `ThinMaskedOpen3` corrected

`ThinMaskedOpen3` (`Cell33Eight.lean`) is FALSE: the mux lift of `layermenu/bzfam/sorter_3_3_1`
(`data/isomask_h3/lift_3_3_1_i0.json`, 1317 gates, `w = 3`) meets every hypothesis with
`KSet` card `3`, an XOR mask, and only `4` classes killed by fixing both other tops. That family has
single-fixing kill `657` at `top_0`, so `peel_eight_of` never sends it to `ThinMaskedOpen3`:
that branch is only reached when no single top fixing kills `4`.

`ThinMaskedOpen3S` adds exactly that hypothesis. It is weaker than `ThinMaskedOpen3`
(`thinS_of_thin`) and still gives `WidthStep 3 8` (`widthStep_three_eight_of_thinS`).

`ThinMaskedSmall` also assumes what a minimal counterexample to the linear chain supplies:
`1 ≤ w` and `N S < 8 (w + 2) - 4` (below the target bound `8 w' - 4` at width `w' = w + 2`).
It is weaker still (`small_of_thinS`) and gives the chain `WidthStep3Lin`, hence
`strictSeparation_three_all_of_small` and the row-3 input of `KeyStep` (`*_small`).
The H3 family (`N S` in the hundreds at width 3, target 20) violates both extra hypotheses.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- No single top fixing kills `4`. -/
def NoKill4 {w : ℕ} (S : Finset (BF (3 * (w + 2)))) : Prop :=
  ∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S)

/-- `ThinMaskedOpen3` with an extra hypothesis `P w S` on the family. -/
def ThinMaskedOpen3P (P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop) : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S → P w S →
    ∀ (S2 : Finset (BF (3 * (w + 2)))), S2 = S.image (precomp (upd (pos i 0) false)) →
    ∀ (g : BF (3 * (w + 2))) (t t' : Fin (3 * (w + 2))), g ∈ S2 → ¬Triv g →
      ¬Sym2 (pos a 0) (pos b 0) g →
      ((t = pos a 0 ∧ t' = pos b 0) ∨ (t = pos b 0 ∧ t' = pos a 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S2, ¬Triv h ∧ Sym2 (pos a 0) (pos b 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S2 (pos a 0) (pos b 0) g).card = 3 →
      Mask.Masked t' false (S2.image (precomp (upd t false))) →
      N ((S2.image (precomp (upd (pos a 0) false))).image (precomp (upd (pos b 0) false))) + 5
        ≤ N S2

/-- **OPEN (thin masked, three keys, corrected).** `ThinMaskedOpen3` plus `NoKill4 S`. -/
def ThinMaskedOpen3S : Prop := ThinMaskedOpen3P fun _ S => NoKill4 S

/-- What a minimal counterexample to the linear width step supplies: `NoKill4`, `w ≥ 1`, and
`N S < 8 (w + 2) - 4` (below the target bound at width `w + 2`). -/
def SmallP (w : ℕ) (S : Finset (BF (3 * (w + 2)))) : Prop :=
  NoKill4 S ∧ 1 ≤ w ∧ N S < 8 * (w + 2) - 4

/-- **OPEN (thin masked, three keys, small families).** -/
def ThinMaskedSmall : Prop := ThinMaskedOpen3P SmallP

theorem thinS_of_thin (H : ThinMaskedOpen3) : ThinMaskedOpen3S :=
  fun w F S hF hS hW i a b hab hia hib hk _ => H w F S hF hS hW i a b hab hia hib hk

theorem noKill4_dual {w : ℕ} {S : Finset (BF (3 * (w + 2)))} (h : NoKill4 S) :
    NoKill4 (S.image dual) := by
  intro i c hc
  have e := N_image_upd_dual S (pos i 0) (!c)
  have e2 := N_dual S
  rw [Bool.not_not] at e
  exact h i (!c) (by omega)

theorem five_of_threeP {P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop} (H : ThinMaskedOpen3P P) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (h4 : P w S) {i a b : Fin 3} (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) :
    N (((S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos a 0) false))).image
        (precomp (upd (pos b 0) false))) + 5 ≤ N (S.image (precomp (upd (pos i 0) false))) := by
  have hR := univ_erase_pair i a b hab hia hib
  obtain ⟨hm, hM, hex, hx, hy⟩ := two_data hF hS hW hab hR
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have hS2 := sl_cmp _ (upd_atom (pos i 0) false) hS
  obtain ⟨g, t, t', hg, hgT, hgP, hrel, hgc⟩ := last_two5_first hS2 hex
  have h3 := three_le_card_KSet hxy hm hM hgP
  by_cases hK : 4 ≤ (KSet (S.image (precomp (upd (pos i 0) false))) (pos a 0) (pos b 0) g).card
  · exact last_two5 hS2 hxy hm hM hx hy hg hgT hgP hrel (hgc false) (Or.inl hK)
  · by_cases hMk : Mask.Masked t' false
        ((S.image (precomp (upd (pos i 0) false))).image (precomp (upd t false)))
    · exact H w F S hF hS hW i a b hab hia hib hk h4 _ rfl g t t' hg hgT hgP hrel hgc
        (by omega) hMk
    · exact last_two5 hS2 hxy hm hM hx hy hg hgT hgP hrel (hgc false) (Or.inr hMk)

theorem peel_eight_zeroP {P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop} (H : ThinMaskedOpen3P P) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (h4 : P w S) (i : Fin 3)
    (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) : Peel 3 w 8 S := by
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hia : i ≠ a := fun h => by
    have : a ∈ (Finset.univ : Finset (Fin 3)).erase i := by rw [hR]; simp
    exact (Finset.mem_erase.1 this).1 h.symm
  have hib : i ≠ b := fun h => by
    have : b ∈ (Finset.univ : Finset (Fin 3)).erase i := by rw [hR]; simp
    exact (Finset.mem_erase.1 this).1 h.symm
  exact peel_three_of_two hF hS hW hR hk (five_of_threeP H hF hS hW h4 hab hia hib hk)

theorem peel_eight_of_threeP {P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop}
    (H : ThinMaskedOpen3P P) (hPd : ∀ {w} (S : Finset (BF (3 * (w + 2)))), P w S → P w (S.image dual))
    {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (h4 : P w S) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S) : Peel 3 w 8 S := by
  cases c
  · exact peel_eight_zeroP H hF hS hW h4 i hk
  · refine peel_dual (peel_eight_zeroP H hF.dualSort (sl_dual hS) ?_ (hPd S h4) i ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · have e := N_image_upd_dual S (pos i 0) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega

theorem peel_eight_ofS (H1 : ThinMaskedOpen3S) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : Peel 3 w 8 S := by
  by_cases h4 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S
  · obtain ⟨i, c, hk⟩ := h4
    exact claimB8_kill hF hS hW i c hk
  · have hn : NoKill4 S := fun i c h' => h4 ⟨i, c, h'⟩
    by_cases h3 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
    · obtain ⟨i, c, hk⟩ := h3
      exact peel_eight_of_threeP H1 (fun S h => noKill4_dual h) hF hS hW hn i c hk
    · exact peel_eight_of_L8 l8Theta hF hS hW fun i c h' => h3 ⟨i, c, h'⟩

/-- **Conditional** (open: `ThinMaskedOpen3S` only): a bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_thinS (H : ThinMaskedOpen3S) : WidthStep 3 8 := by
  intro w B hw hB S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  obtain ⟨S', G, hG, hS', hW', hN⟩ := peel_eight_ofS H hF hS hW
  have := hB S' G hG hS' hW'
  omega

/-- **Conditional** (open: `ThinMaskedOpen3S` only): strict separation, three keys, width `≥ 2`. -/
theorem strictSeparation_three_all_of_thinS (H : ThinMaskedOpen3S) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_of_step (widthStep_three_eight_of_thinS H) k

/-! ### The small-family version -/

theorem smallP_dual {w : ℕ} (S : Finset (BF (3 * (w + 2)))) (h : SmallP w S) :
    SmallP w (S.image dual) :=
  ⟨noKill4_dual h.1, h.2.1, by rw [N_dual]; exact h.2.2⟩

theorem small_of_thinS (H : ThinMaskedOpen3S) : ThinMaskedSmall :=
  fun w F S hF hS hW i a b hab hia hib hk hP => H w F S hF hS hW i a b hab hia hib hk hP.1

theorem peel_eight_ofSmall (H1 : ThinMaskedSmall) {w : ℕ} (hw : 1 ≤ w)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (hs : N S < 8 * (w + 2) - 4) : Peel 3 w 8 S := by
  by_cases h4 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S
  · obtain ⟨i, c, hk⟩ := h4
    exact claimB8_kill hF hS hW i c hk
  · have hn : NoKill4 S := fun i c h' => h4 ⟨i, c, h'⟩
    by_cases h3 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
    · obtain ⟨i, c, hk⟩ := h3
      exact peel_eight_of_threeP H1 smallP_dual hF hS hW ⟨hn, hw, hs⟩ i c hk
    · exact peel_eight_of_L8 l8Theta hF hS hW fun i c h' => h3 ⟨i, c, h'⟩

/-- The width step along the chain the separation proof uses: bound `8 w - 4` at width `w ≥ 2`. -/
def WidthStep3Lin : Prop :=
  ∀ w : ℕ, 2 ≤ w → SortFamBound 3 w (8 * w - 4) → SortFamBound 3 (w + 1) (8 * (w + 1) - 4)

/-- **Conditional** (open: `ThinMaskedSmall` only). A family at width `w + 1` with `N S` already
`≥ 8 (w + 1) - 4` needs nothing; otherwise it is small and the peel applies. -/
theorem widthStep3Lin_of_small (H : ThinMaskedSmall) : WidthStep3Lin := by
  intro w hw hB S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  by_cases hs : 8 * (v + 1 + 1) - 4 ≤ N S
  · exact hs
  · obtain ⟨S', G, hG, hS', hW', hN⟩ := peel_eight_ofSmall H (by omega) hF hS hW (by omega)
    have := hB S' G hG hS' hW'
    omega

theorem sortFamBound_three_lin (H : WidthStep3Lin) : ∀ k : ℕ, SortFamBound 3 (2 + k) (8 * (2 + k) - 4)
  | 0 => sortFamBound_general (by omega) 2 (by omega)
  | k + 1 => H (2 + k) (by omega) (sortFamBound_three_lin H k)

/-- **Conditional** (open: `ThinMaskedSmall` only): strict separation, three keys, width `≥ 2`. -/
theorem strictSeparation_three_all_of_small (H : ThinMaskedSmall) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_three_lin (widthStep3Lin_of_small H) k) (by omega)

theorem row3_of_small (H : ThinMaskedSmall) {w : ℕ} (hw : 2 ≤ w) : SortFamBound 3 w (8 * w - 4) := by
  have := sortFamBound_three_lin (widthStep3Lin_of_small H) (w - 2)
  rwa [show 2 + (w - 2) = w by omega] at this

/-- **Conditional** (open: `KeyStepStrong (4w-2)`, `ThinMaskedSmall`): all `n ≥ 3`, `w ≥ 2`. -/
theorem strictSeparation_all_of_strong_small (hK : KeyStepStrong (fun w => 4 * w - 2))
    (H : ThinMaskedSmall) {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) : StrictSeparation n w :=
  strictSeparation_of_keyStepStrong hK hn hw (row3_of_small H hw)

/-- **Conditional** (open: `KeyStepLin 4 K 2 3`, `ThinMaskedSmall`): all `n ≥ 3`, `w ≥ 2`. -/
theorem strictSeparation_of_lin_four_small {K : ℕ} (hK : K ≤ 2) (h : KeyStepLin 4 K 2 3)
    (H : ThinMaskedSmall) {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) : StrictSeparation n w := by
  refine strictSeparation_of_lin h hn (by omega) hw (by omega) (row3_of_small H hw) ?_
  have := keyStep_arith hn hw
  have h2 : (n - 3) * (4 * w - 2) ≤ (n - 3) * (4 * w - K) := Nat.mul_le_mul_left _ (by omega)
  omega

end SortVsCheck
