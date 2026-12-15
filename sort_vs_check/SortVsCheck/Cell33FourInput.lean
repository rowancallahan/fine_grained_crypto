module

public import SortVsCheck.Cell33Readers

/-! # Reducing the thirteen-class case to four free inputs -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Fix the top bits of keys `i` and `j` to zero. The representation keeps the original
input type, with both fixed coordinates ignored by every restricted function. -/
noncomputable def twoTopZero (S : Finset (BF (3 * 2))) (i j : Fin 3) :
    Finset (BF (3 * 2)) :=
  (S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos j 0) false))

/-- A zero fixing that loses three classes can be followed by another, on a distinct
top bit, that loses at least three more. -/
theorem twoTopZero_loss {S : Finset (BF (3 * 2))}
    {F : (Fin (3 * 2) → Bool) → Fin (3 * 2) → Bool}
    (hF : IsSort (n := 3) (w := 2) F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (i : Fin 3) (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) :
    ∃ j : Fin 3, i ≠ j ∧ N (twoTopZero S i j) + 6 ≤ N S := by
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
  obtain ⟨hm, hM, hex, _, _⟩ := two_data (w := 0) hF hS hW hab hR
  have hxy : (pos a 0 : Fin (3 * 2)) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have hS₂ := sl_cmp _ (upd_atom (pos i 0) false) hS
  obtain ⟨g, t, t', hg, hgT, hgP, hrel, hgc⟩ := last_two5_first hS₂ hex
  have h3 := three_le_card_KSet hxy hm hM hgP
  have ht : t = pos a 0 ∨ t = pos b 0 := hrel.imp And.left And.left
  have hl := lemma_K hxy ht hg hgT hgP (hgc false)
  rcases ht with rfl | rfl
  · refine ⟨a, hia, ?_⟩
    unfold twoTopZero
    omega
  · refine ⟨b, hib, ?_⟩
    unfold twoTopZero
    omega

/-- A thirteen-class sorter has a four-input restriction with at most seven classes
either directly or after dualizing the sorter and its family. -/
theorem extremal_three_two_fourInput {S : Finset (BF (3 * 2))}
    {F : (Fin (3 * 2) → Bool) → Fin (3 * 2) → Bool}
    (hF : IsSort (n := 3) (w := 2) F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (hN : N S = 13) :
    (∃ i j : Fin 3, i ≠ j ∧ N (twoTopZero S i j) ≤ 7) ∨
    (∃ i j : Fin 3, i ≠ j ∧ N (twoTopZero (S.image dual) i j) ≤ 7) := by
  have hB : SortFamBound 3 1 6 := sortFamBound_general (by decide) 1 (by decide)
  have hno : ¬Peel 3 0 8 S := by
    rintro ⟨T, G, hG, hT, hV, hloss⟩
    have := hB T G hG hT hV
    omega
  obtain ⟨i, c, hk⟩ : ∃ (i : Fin 3) (c : Bool),
      N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S := by
    by_contra h
    exact hno (peel_eight_of_L8 l8Theta hF hS hW (fun i c hk => h ⟨i, c, hk⟩))
  cases c
  · obtain ⟨j, hij, hl⟩ := twoTopZero_loss hF hS hW i hk
    exact Or.inl ⟨i, j, hij, by omega⟩
  · have hd := N_dual S
    have hu := N_image_upd_dual S (pos i 0) true
    simp only [Bool.not_true] at hu
    have hWD : ∀ p, IsWire (S.image dual) (fun z => dualSort F z p) := by
      intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    obtain ⟨j, hij, hl⟩ := twoTopZero_loss hF.dualSort (sl_dual hS) hWD i (by omega)
    exact Or.inr ⟨i, j, hij, by omega⟩

/-- Open finite target for the conditional width-two improvement. Each restriction
sets two distinct top bits to zero, leaving the three low bits and one top bit. -/
def FourInputLowerOpen : Prop :=
  ∀ (S : Finset (BF (3 * 2))) (F : (Fin (3 * 2) → Bool) → Fin (3 * 2) → Bool),
    IsSort (n := 3) (w := 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ i j : Fin 3, i ≠ j → 8 ≤ N (twoTopZero S i j)

/-- The finite four-input lower bound raises the width-two bound from thirteen
to fourteen classes. -/
theorem sortFamBound_three_two_of_fourInput (H : FourInputLowerOpen) : SortFamBound 3 2 14 := by
  intro S F hF hS hW
  have hB : SortFamBound 3 2 13 :=
    widthStep_three_seven 1 6 (by decide) (sortFamBound_general (by decide) 1 (by decide))
  by_contra h
  have hsize := hB S F hF hS hW
  have he : N S = 13 := by omega
  rcases extremal_three_two_fourInput hF hS hW he with ⟨i, j, hij, hl⟩ | ⟨i, j, hij, hl⟩
  · have := H S F hF hS hW i j hij
    omega
  · have hWD : ∀ p, IsWire (S.image dual) (fun z => dualSort F z p) := by
      intro p
      obtain ⟨i', j', rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    have := H _ _ hF.dualSort (sl_dual hS) hWD i j hij
    omega

end SortVsCheck
