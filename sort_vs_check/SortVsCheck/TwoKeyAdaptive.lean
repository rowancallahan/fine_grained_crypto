module

public import SortVsCheck.TwoKeyAM0

/-!
# Two keys: the adaptive peel

The peel `embc c w` prepends the bit `c` to both keys. For `c = false` it is `emb0`. Since both
top bits are then equal, the order of the keys is decided by the low bits, so the image of a
sorter family contains the sorter outputs on `w` bits, for either constant. The all-readers and
contraction bounds are `c`-agnostic. `TwoKeyAM0OpenAdaptive` asks for a fifth kill at **some**
`c`, which is all `WidthStep 2 5` needs.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-- Prepend the bit `c` to both keys. -/
def embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) : Fin (2 * (w + 1)) → Bool :=
  ofKeys fun i => Fin.cons (α := fun _ => Bool) c (key z i)

theorem embc_false (w : ℕ) : embc false w = emb0 w := rfl

@[simp] theorem embc_zero (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) :
    embc c w z (pos i 0) = c := by
  simp [embc]

@[simp] theorem embc_succ (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) (j : Fin w) :
    embc c w z (pos i j.succ) = z (pos i j) := by
  simp [embc, key]

theorem embc_atom (c : Bool) (w : ℕ) (p : Fin (2 * (w + 1))) :
    Atom (fun z => embc c w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero => exact Or.inl ⟨c, by funext z; simp⟩
  | succ j => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem val_key_embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) :
    val (key (embc c w z) i) = c.toNat * 2 ^ w + val (key z i) := by
  rw [val_cons]
  have h0 : key (embc c w z) i 0 = c := embc_zero c w z i
  have h1 : (fun j : Fin w => key (embc c w z) i j.succ) = key z i := by
    funext j; exact embc_succ c w z i j
  rw [h0, h1]

theorem sort2_embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) (j : Fin w) :
    sort2 (w + 1) (embc c w z) (pos i j.succ) = sort2 w z (pos i j) := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · rw [sort2_of_le h, sort2_of_le (by rw [val_key_embc, val_key_embc]; omega), embc_succ]
  · rw [sort2_of_gt h, sort2_of_gt (by rw [val_key_embc, val_key_embc]; omega), embc_succ]

/-- The image of a sorter family under the peel contains the sorter outputs on `w` bits. -/
theorem isWire_sort2_embc (c : Bool) {w : ℕ} {S : Finset (BF (2 * (w + 1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 1) z p)) :
    ∀ p, IsWire (S.image (precomp (embc c w))) (fun z => sort2 w z p) := by
  intro p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have e : (fun z => sort2 w z (pos i j)) =
      precomp (embc c w) (fun z => sort2 (w + 1) z (pos i j.succ)) := by
    funext z; exact (sort2_embc c w z i j).symm
  rw [e]
  exact isWire_cmp _ (embc_atom c w) (hW _)

/-! ### The bounds for any constant -/

/-- Contraction classes of the peel at `c`, with `AND`, `OR`. -/
noncomputable def TopKillsCc (c : Bool) (w : ℕ) (L : List (BF (2 * (w + 2)))) :
    Finset (BF (2 * (w + 2))) :=
  CK (embc c (w + 1)) L ∪
    {norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)),
     norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))}

theorem topKillsCc_false (w : ℕ) (L : List (BF (2 * (w + 2)))) :
    TopKillsCc false w L = TopKillsC w L := rfl

/-- **Contraction bound for the top layer, any constant `c`.** -/
theorem top_contr_boundc (c : Bool) {w : ℕ} {L : List (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire L.toFinset (fun z => sort2 (w + 2) z p)) :
    N (L.toFinset.image (precomp (embc c (w + 1)))) + (TopKillsCc c w L).card ≤
      N L.toFinset := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, _⟩ := top_data hW
  have ha : Triv (precomp (embc c (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0))) :=
    Or.inl ⟨c && c, funext fun z => by simp [precomp]⟩
  have ho : Triv (precomp (embc c (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))) :=
    Or.inl ⟨c || c, funext fun z => by simp [precomp]⟩
  refine contr_drop (embc c (w + 1)) (embc_atom c (w + 1)) L _ ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, hm, and_not_triv' hxy, rfl⟩
    · exact ⟨_, hM, or_not_triv' hxy, rfl⟩
  · intro f _ hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with e | e
    · exact (triv_congr (cmp_congr _ e)).2 ha
    · exact (triv_congr (cmp_congr _ e)).2 ho

/-- Five contraction classes at `c` give the fifth kill at `c`. -/
theorem step5_of_contr5c (c : Bool) {w : ℕ} {S : Finset (BF (2 * (w + 2)))}
    {L : List (BF (2 * (w + 2)))} (hL : L.toFinset = S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p))
    (h5 : 5 ≤ (TopKillsCc c w L).card) :
    N (S.image (precomp (embc c (w + 1)))) + 5 ≤ N S := by
  subst hL
  have := top_contr_boundc c hW
  omega

/-! ### The adaptive open proposition -/

/-- **REFUTED:** `SortVsCheck.CircTest.not_twoKeyAM0OpenAdaptive` (TopFiveRefute.lean), from a 21-gate width-3 sorter whose top tie loses exactly 4 at both values. Kept for reference; do not use.

**OPEN (adaptive AM-0 core).** As `TwoKeyAM0Open`, but the fifth kill may happen at either
constant: if no constant has five contraction classes (`|TopKillsCc c| ≤ 4` for both `c`), then
some `c` loses five classes under the peel `embc c`. -/
def TwoKeyAM0OpenAdaptive : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))) (L : List (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → L.toFinset = S → SLOrder L →
    ∀ (g : BF (2 * (w + 2))) (t t' : Fin (2 * (w + 2))), g ∈ S → ¬Triv g →
      ¬Sym2 (pos 0 0) (pos 1 0) g →
      ((t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S (pos 0 0) (pos 1 0) g).card = 3 →
      Mask.Masked t' false (S.image (precomp (upd t false))) →
      (∀ c, (TopKillsCc c w L).card ≤ 4) →
      ∃ c, N (S.image (precomp (embc c (w + 1)))) + 5 ≤ N S

theorem adaptive_of_am0 (H : TwoKeyAM0Open) : TwoKeyAM0OpenAdaptive := by
  intro w S L hS hW hL hLo g t t' hg hgT hgP hrel hgc hK hMk hc
  exact ⟨false, H w S L hS hW hL hLo g t t' hg hgT hgP hrel hgc hK hMk (hc false)⟩

/-- **CONDITIONAL on `TwoKeyAM0OpenAdaptive`.** Some peel loses five classes. -/
theorem step5_exists_of_adaptive (H : TwoKeyAM0OpenAdaptive) {w : ℕ}
    {S : Finset (BF (2 * (w + 2)))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    ∃ c, N (S.image (precomp (embc c (w + 1)))) + 5 ≤ N S := by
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
  obtain ⟨L, hL, hLo⟩ := exists_list_of_sl hS
  by_cases hK : 4 ≤ (KSet S (pos 0 0) (pos 1 0) g).card
  · exact ⟨false, step5_of_K4 hS hg hgT hgP hrel (hgc false) hK hW⟩
  · by_cases hMk : Mask.Masked t' false (S.image (precomp (upd t false)))
    · by_cases h5 : ∃ c, 5 ≤ (TopKillsCc c w L).card
      · obtain ⟨c, hc⟩ := h5
        exact ⟨c, step5_of_contr5c c hL hW hc⟩
      · have h5' : ∀ c, ¬ 5 ≤ (TopKillsCc c w L).card := fun c hc => h5 ⟨c, hc⟩
        exact H w S L hS hW hL hLo g t t' hg hgT hgP hrel hgc (by omega) hMk
          (fun c => by have := h5' c; omega)
    · exact ⟨false, step5_of_unmasked hS hg hgT hgP hrel (hgc false) hW hMk⟩

/-- **CONDITIONAL on `TwoKeyAM0OpenAdaptive`.** One more bit pair costs five classes. -/
theorem twoKeyN_succ5_of_adaptive (H : TwoKeyAM0OpenAdaptive) {w B : ℕ}
    (h : TwoKeyN (w + 1) B) : TwoKeyN (w + 2) (B + 5) := by
  intro S hS hW
  obtain ⟨c, h5⟩ := step5_exists_of_adaptive H hS hW
  have ih := h (S.image (precomp (embc c (w + 1)))) (sl_cmp _ (embc_atom c (w + 1)) hS)
    (isWire_sort2_embc c hW)
  omega

/-- **CONDITIONAL on `TwoKeyAM0OpenAdaptive`.** The width step for two keys costs five. -/
theorem widthStep_two_five_of_adaptive (H : TwoKeyAM0OpenAdaptive) : WidthStep 2 5 := by
  intro w B hw h
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  exact twoKeyN_iff.2 (twoKeyN_succ5_of_adaptive H (twoKeyN_iff.1 h))

/-- **CONDITIONAL on `TwoKeyAM0OpenAdaptive`.** Two keys of `w ≥ 2` bits: `5 * w - 3` classes. -/
theorem sortFamBound_two_5w_of_adaptive (H : TwoKeyAM0OpenAdaptive) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 2 w (5 * w - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 2 + k := ⟨w - 2, by omega⟩
  have := sortFamBound_add (widthStep_two_five_of_adaptive H) (by omega) sortFamBound_two_two k
  rwa [show 7 + k * 5 = 5 * (2 + k) - 3 by omega] at this

end SortVsCheck
