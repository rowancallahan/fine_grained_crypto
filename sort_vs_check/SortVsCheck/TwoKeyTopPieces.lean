module

public import SortVsCheck.TwoKeyTopSix
public import SortVsCheck.TwoKeyFive

/-!
# Pieces of the two-key top step (`TwoKeyTopSix`)

Lemma K (`lemma_K`): fixing the top variable `t` read by the first non-symmetric gate `g` kills
the whole set `K = {g} ∪ {classes that are functions of the two top bits}`; the other top bit
then kills one more (`Mask.drop_one`), or two if the family is not masked there
(`Mask.masking_dichotomy`). So the tie `a_top = b_top = 0` kills

* `≥ |K| + 1` always (`tieKill_of_K`),
* `≥ |K| + 2` when unmasked (`tieKill_of_K_unmasked`).

Since `|K| ≥ 3`, this proves six in the cases `|K| ≥ 5`, and `|K| = 4` unmasked.

* S1 `TwoKeyTopFive` (kill ≥ 5) follows from `TwoKeyThinMaskedOpen` (the case `|K| = 3`, masked).
* S `TwoKeyTopSix` follows from `TwoKeySixResidualOpen`: the cases `|K| = 3`, or `|K| = 4` and masked.

Both residual Props are OPEN and appear only as hypotheses.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- S1: some top tie removes at least five classes (two keys, width `w + 2 ≥ 3`). -/
def TwoKeyTopFive : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S ∨
      N ((S.image dual).image (precomp (emb0 (w + 1)))) + 5 ≤ N S

theorem twoKeyTopFive_of_thinMasked (H : TwoKeyThinMaskedOpen) : TwoKeyTopFive :=
  fun _ _ _ hS hW => Or.inl (step5_of_open H hS hW)

/-- The tie at `0` kills `|K| + 1`. -/
theorem tieKill_of_K {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    {g : BF (2 * (w + 2))} {t t' : Fin (2 * (w + 2))}
    (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 (pos 0 0) (pos 1 0) g)
    (hrel : (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0))
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g))
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    N (S.image (precomp (emb0 (w + 1)))) + (KSet S (pos 0 0) (pos 1 0) g).card + 1 ≤ N S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  have ht : t = pos 0 0 ∨ t = pos 1 0 := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have ht' : t' = pos 0 0 ∨ t' = pos 1 0 := by rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP hgc
  obtain ⟨_, _, hoS⟩ := top_data hW
  obtain ⟨hT, hI⟩ := lowOut_dep w hrel
  have hB := Mask.drop_one (sl_cmp _ (upd_atom t false) hS) t' false
    ⟨_, Finset.mem_image_of_mem _ hoS, hT, hI⟩
  have hC := emb_le_two w S ht ht'
  omega

/-- Unmasked: the tie at `0` kills `|K| + 2`. -/
theorem tieKill_of_K_unmasked {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    {g : BF (2 * (w + 2))} {t t' : Fin (2 * (w + 2))}
    (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 (pos 0 0) (pos 1 0) g)
    (hrel : (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0))
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g))
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p))
    (hU : ¬Mask.Masked t' false (S.image (precomp (upd t false)))) :
    N (S.image (precomp (emb0 (w + 1)))) + (KSet S (pos 0 0) (pos 1 0) g).card + 2 ≤ N S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  have ht : t = pos 0 0 ∨ t = pos 1 0 := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have ht' : t' = pos 0 0 ∨ t' = pos 1 0 := by rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP hgc
  obtain ⟨_, _, hoS⟩ := top_data hW
  obtain ⟨hT, hI⟩ := lowOut_dep w hrel
  have hB : N ((S.image (precomp (upd t false))).image (precomp (upd t' false))) + 2 ≤
      N (S.image (precomp (upd t false))) := by
    rcases Mask.masking_dichotomy (sl_cmp _ (upd_atom t false) hS) t' false
      ⟨_, Finset.mem_image_of_mem _ hoS, hT, hI⟩ with h | h
    · exact h
    · exact absurd h hU
  have hC := emb_le_two w S ht ht'
  omega

/-- **REFUTED (table level):** `CircTest.astraFive_tables` (AstraFive.lean) is a 224-gate width-3 sorter losing exactly five classes under all six ties; the transfer from tables to `N` is by hand. Kept for reference; do not use. (Via `twoKeyTopSix_from1_of_residual` it implies `TwoKeyTopSixFrom1`, refuted at width 3.)

Formerly **OPEN residual of S** (width `w + 2 ≥ 3`): the cases `|K| = 3`, and `|K| = 4` with the family
masked at the other top bit after `t := false`. -/
def TwoKeySixResidualOpen : Prop :=
  ∀ (w : ℕ), 1 ≤ w → ∀ (S : Finset (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (g : BF (2 * (w + 2))) (t t' : Fin (2 * (w + 2))), g ∈ S → ¬Triv g →
      ¬Sym2 (pos 0 0) (pos 1 0) g →
      ((t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      ((KSet S (pos 0 0) (pos 1 0) g).card = 3 ∨
        ((KSet S (pos 0 0) (pos 1 0) g).card = 4 ∧
          Mask.Masked t' false (S.image (precomp (upd t false))))) →
      N (S.image (precomp (emb0 (w + 1)))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (emb0 (w + 1)))) + 6 ≤ N S

/-- **S from its residual**, for every width `w + 2 ≥ 3` (the form `TwoKeyTopSixFrom1`).
All other cases of the six are proved. -/
theorem twoKeyTopSix_from1_of_residual (H : TwoKeySixResidualOpen) :
    ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
      (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
      N (S.image (precomp (emb0 (w + 1)))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (emb0 (w + 1)))) + 6 ≤ N S := by
  intro w hw S hS hW
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, hoS⟩ := top_data hW
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (Sym2 (pos 0 0) (pos 1 0)) (fun _ _ => rfl) sym2_op
      ⟨lowOut w, hoS, lowOut_notTriv w, lowOut_notSym w⟩
  have ht' : t = pos 0 0 ∨ t = pos 1 0 := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap (pos 0 0) (pos 1 0) t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  obtain ⟨t', hrel⟩ : ∃ t' : Fin (2 * (w + 2)),
      (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0) := by
    rcases ht' with h | h
    · exact ⟨pos 1 0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨pos 0 0, Or.inr ⟨h, rfl⟩⟩
  have h3 := three_le_card_KSet hxy hm hM hgP
  have hK := tieKill_of_K hS hg hgT hgP hrel (hgc false) hW
  by_cases h5 : 5 ≤ (KSet S (pos 0 0) (pos 1 0) g).card
  · exact Or.inl (by omega)
  by_cases h4 : (KSet S (pos 0 0) (pos 1 0) g).card = 4
  · by_cases hMk : Mask.Masked t' false (S.image (precomp (upd t false)))
    · exact H w hw S hS hW g t t' hg hgT hgP hrel hgc (Or.inr ⟨h4, hMk⟩)
    · have := tieKill_of_K_unmasked hS hg hgT hgP hrel (hgc false) hW hMk
      exact Or.inl (by omega)
  · exact H w hw S hS hW g t t' hg hgT hgP hrel hgc (Or.inl (by omega))

theorem twoKeyTopSix_of_residual (H : TwoKeySixResidualOpen) : TwoKeyTopSix :=
  fun w hw => twoKeyTopSix_from1_of_residual H w (by omega)

end SortVsCheck

#print axioms SortVsCheck.twoKeyTopFive_of_thinMasked
#print axioms SortVsCheck.twoKeyTopSix_of_residual
