module

public import SortVsCheck.Cell33ThinMask

/-!
# `ThinMaskedAdapt`: an existential (adaptive) weakening of the isolated case

`ThinMaskedOpen3` is consumed only through `five_of_three`: with the top `i` fixed to `0` (kill `≥ 3`),
fixing the other two tops loses five more classes.  The proof of that step needs ONE gate `g` of
`S2 = S | top_i := 0` (non-trivial, not symmetric in `(x, y)`, reading `t ∈ {x, y}`, collapsing under
both `t := c`) together with one of: `|KSet| ≥ 4`, `S2 | t := 0` not masked at `t'`, or a `TwoKill`
at `t'`.  `ThinMaskedOpen3` / `IsolatedMaskImpossible` fix `g` to the `first_bad` gate;
`ThinMaskedAdapt` only asks that SOME admissible `g` (with its `t`) lands in one of these three cases.

* `ThinMaskedAdapt`: the statement.
* `five_of_adapt`, `peel_eight_of_three_adapt`, `peel_eight_of_adapt`, `widthStep_three_eight_of_adapt`,
  `strictSeparation_three_all_of_adapt`: the assembly (unconditional `L8Theta` from `l8Theta`).
* `thinMaskedAdapt_of_impossible`: `IsolatedMaskImpossible → ThinMaskedAdapt` (so Adapt is no
  stronger than the previous open statement).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- **FALSE AS STATED (adaptive thin-masked):** the H3 mux lift `data/isomask_h3/lift_3_3_1_i0.json` (i = 0, c = 0) has no admissible choice satisfying any of the three alternatives (checked in `data/cell33/H3CHECK.md`); it has a single top kill 657, so a `NoKill4` hypothesis (`Cell33ThinFix.lean`) would exclude it. Was: OPEN.  In the situation of `ThinMaskedOpen3` (kill `≥ 3` at top `i`),
some admissible gate `g` of `S2 = S | top_i := 0` (with its `t`, `t'`) has `|KSet| ≥ 4`, or
`S2 | t := 0` unmasked at `t'`, or a `TwoKill` at `t'`. -/
def ThinMaskedAdapt : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S →
    ∃ (g : BF (3 * (w + 2))) (t t' : Fin (3 * (w + 2))),
      g ∈ S.image (precomp (upd (pos i 0) false)) ∧ ¬Triv g ∧
      ¬Sym2 (pos a 0) (pos b 0) g ∧
      ((t = pos a 0 ∧ t' = pos b 0) ∨ (t = pos b 0 ∧ t' = pos a 0)) ∧
      (∀ c, Triv (precomp (upd t c) g) ∨
        ∃ h ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv h ∧ Sym2 (pos a 0) (pos b 0) h ∧
          norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) ∧
      (4 ≤ (KSet (S.image (precomp (upd (pos i 0) false))) (pos a 0) (pos b 0) g).card ∨
        ¬Mask.Masked t' false ((S.image (precomp (upd (pos i 0) false))).image
          (precomp (upd t false))) ∨
        Mask.TwoKill t' false ((S.image (precomp (upd (pos i 0) false))).image
          (precomp (upd t false))))

/-- Five more after one top is fixed to `0`, conditional on `ThinMaskedAdapt`. -/
theorem five_of_adapt (H : ThinMaskedAdapt) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) {i a b : Fin 3} (hab : a ≠ b) (hia : i ≠ a)
    (hib : i ≠ b) (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) :
    N (((S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos a 0) false))).image
        (precomp (upd (pos b 0) false))) + 5 ≤ N (S.image (precomp (upd (pos i 0) false))) := by
  have hR := univ_erase_pair i a b hab hia hib
  obtain ⟨hm, hM, hex, hx, hy⟩ := two_data hF hS hW hab hR
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  obtain ⟨g, t, t', hg, hgT, hgP, hrel, hgc, hcase⟩ := H w F S hF hS hW i a b hab hia hib hk
  have h3 := three_le_card_KSet hxy hm hM hgP
  by_cases hK : 4 ≤ (KSet (S.image (precomp (upd (pos i 0) false))) (pos a 0) (pos b 0) g).card
  · exact last_two5 (sl_cmp _ (upd_atom (pos i 0) false) hS) hxy hm hM hx hy hg hgT hgP hrel
      (hgc false) (Or.inl hK)
  · rcases hcase with h | h | h
    · exact absurd h hK
    · exact last_two5 (sl_cmp _ (upd_atom (pos i 0) false) hS) hxy hm hM hx hy hg hgT hgP hrel
        (hgc false) (Or.inr h)
    · exact five_of_twoKill hxy hg hgT hgP hrel hgc (by omega) h

/-- Peel of cost `8` from a single-fixing kill `≥ 3` at `c = 0`, conditional on `ThinMaskedAdapt`. -/
theorem peel_eight_zero_adapt (H : ThinMaskedAdapt) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3)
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
  exact peel_three_of_two hF hS hW hR hk (five_of_adapt H hF hS hW hab hia hib hk)

/-- A single-fixing kill `≥ 3` (any top, any constant) gives a peel of cost `8`. -/
theorem peel_eight_of_three_adapt (H : ThinMaskedAdapt) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S) : Peel 3 w 8 S := by
  cases c
  · exact peel_eight_zero_adapt H hF hS hW i hk
  · refine peel_dual (peel_eight_zero_adapt H hF.dualSort (sl_dual hS) ?_ i ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · have e := N_image_upd_dual S (pos i 0) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega

theorem peel_eight_of_adapt (H : ThinMaskedAdapt) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : Peel 3 w 8 S := by
  by_cases h4 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S
  · obtain ⟨i, c, hk⟩ := h4
    exact claimB8_kill hF hS hW i c hk
  · by_cases h3 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
    · obtain ⟨i, c, hk⟩ := h3
      exact peel_eight_of_three_adapt H hF hS hW i c hk
    · exact peel_eight_of_L8 l8Theta hF hS hW fun i c h' => h3 ⟨i, c, h'⟩

/-- **Conditional** (open: `ThinMaskedAdapt` only): a bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_adapt (H : ThinMaskedAdapt) : WidthStep 3 8 := by
  intro w B hw hB S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  obtain ⟨S', G, hG, hS', hW', hN⟩ := peel_eight_of_adapt H hF hS hW
  have := hB S' G hG hS' hW'
  omega

/-- **Conditional** (open: `ThinMaskedAdapt` only): strict separation for three keys at every width
`≥ 2`. -/
theorem strictSeparation_three_all_of_adapt (H : ThinMaskedAdapt) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_of_step (widthStep_three_eight_of_adapt H) k

/-- `ThinMaskedAdapt` is no stronger than `IsolatedMaskImpossible`: take the `first_bad` gate. -/
theorem thinMaskedAdapt_of_impossible (H : IsolatedMaskImpossible) : ThinMaskedAdapt := by
  intro w F S hF hS hW i a b hab hia hib hk
  have hR := univ_erase_pair i a b hab hia hib
  obtain ⟨hm, hM, hex, -, -⟩ := two_data hF hS hW hab hR
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have hS2 := sl_cmp _ (upd_atom (pos i 0) false) hS
  obtain ⟨g, t, t', hg, hgT, hgP, hrel, hgc⟩ := last_two5_first hS2 hex
  have h3 := three_le_card_KSet hxy hm hM hgP
  refine ⟨g, t, t', hg, hgT, hgP, hrel, hgc, ?_⟩
  by_cases hK : 4 ≤ (KSet (S.image (precomp (upd (pos i 0) false))) (pos a 0) (pos b 0) g).card
  · exact Or.inl hK
  · by_cases hMk : Mask.Masked t' false
        ((S.image (precomp (upd (pos i 0) false))).image (precomp (upd t false)))
    · by_cases hT : Mask.TwoKill t' false
          ((S.image (precomp (upd (pos i 0) false))).image (precomp (upd t false)))
      · exact Or.inr (Or.inr hT)
      · exact (H w F S hF hS hW i a b hab hia hib hk _ rfl g t t' hg hgT hgP hrel hgc
          (by omega) hMk hT).elim
    · exact Or.inr (Or.inl hMk)

end SortVsCheck
