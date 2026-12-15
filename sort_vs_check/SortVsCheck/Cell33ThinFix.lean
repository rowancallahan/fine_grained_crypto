module

public import SortVsCheck.Cell33EightRest

/-!
# `ThinMaskedOpen3` corrected

`ThinMaskedOpen3` (`Cell33Eight.lean`) is FALSE: the mux lift of `layermenu/bzfam/sorter_3_3_1`
(`data/isomask_h3/lift_3_3_1_i0.json`, 1317 gates, `w = 3`) meets every hypothesis with
`KSet` card `3`, an XOR mask, and only `4` classes killed by fixing both other tops. That family has
single-fixing kill `657` at `top_0`, so `peel_eight_of` never sends it to `ThinMaskedOpen3`:
that branch is only reached when no single top fixing kills `4`.

`ThinMaskedOpen3S` adds exactly that hypothesis. It is weaker than `ThinMaskedOpen3`
(`thinS_of_thin`) and still gives `WidthStep 3 8` (`widthStep_three_eight_of_thinS`).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- No single top fixing kills `4`. -/
def NoKill4 {w : ℕ} (S : Finset (BF (3 * (w + 2)))) : Prop :=
  ∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S)

/-- **OPEN (thin masked, three keys, corrected).** `ThinMaskedOpen3` plus `NoKill4 S`. -/
def ThinMaskedOpen3S : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S → NoKill4 S →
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

theorem thinS_of_thin (H : ThinMaskedOpen3) : ThinMaskedOpen3S :=
  fun w F S hF hS hW i a b hab hia hib hk _ => H w F S hF hS hW i a b hab hia hib hk

theorem noKill4_dual {w : ℕ} {S : Finset (BF (3 * (w + 2)))} (h : NoKill4 S) :
    NoKill4 (S.image dual) := by
  intro i c hc
  have e := N_image_upd_dual S (pos i 0) (!c)
  have e2 := N_dual S
  rw [Bool.not_not] at e
  exact h i (!c) (by omega)

theorem five_of_threeS (H : ThinMaskedOpen3S) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (h4 : NoKill4 S) {i a b : Fin 3} (hab : a ≠ b)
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

theorem peel_eight_zeroS (H : ThinMaskedOpen3S) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (h4 : NoKill4 S) (i : Fin 3)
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
  exact peel_three_of_two hF hS hW hR hk (five_of_threeS H hF hS hW h4 hab hia hib hk)

theorem peel_eight_of_threeS (H : ThinMaskedOpen3S) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (h4 : NoKill4 S) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S) : Peel 3 w 8 S := by
  cases c
  · exact peel_eight_zeroS H hF hS hW h4 i hk
  · refine peel_dual (peel_eight_zeroS H hF.dualSort (sl_dual hS) ?_ (noKill4_dual h4) i ?_)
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
      exact peel_eight_of_threeS H1 hF hS hW hn i c hk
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

end SortVsCheck
