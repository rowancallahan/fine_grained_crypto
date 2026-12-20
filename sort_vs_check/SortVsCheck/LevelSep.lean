module

public import SortVsCheck.BottomPeel
public import SortVsCheck.Cell32Fourteen
public import SortVsCheck.TwoKeyBase8

/-!
# Level-separable sorter families

A family of width `w+1` is *separable at the bottom level* when it splits as `S = T ∪ D`:
- `T` is the set of members not depending on the bottom bits (`BotIndep`), and it is
  straight-line on its own;
- `D` is the rest (each member depends on the bottom bits), derived over `T`.

In other words, no bottom-independent class is computed from a bottom-dependent one:
there are no cancellation gates at this level.

Proved:
- `sep_step`: for a separable sorter family, `B + G ≤ N S`. Here `B` is any width-`w` bound and
  `G` is the bottom-level cost, the named hypothesis `BottomLevelCost n w G`. The upper outputs
  lie in `T` (`upper_botIndep`), so `T` carries a width-`w` sorter. The bottom outputs are
  derived over `T` and are paid for in `D`.
- `sepFamBound_succ`, `sepFamBound_three`: separable at every level (`FullSep`) gives
  `8w - 2` for three keys, assuming only `BottomLevelEight`.
- `sortFamBound_succ_of_cancel`: the general step equals the separable step plus the open
  step for families with cancellation gates at the bottom level (`CancelStepOpen`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- The prefix part (all bits but the bottom one of each key). -/
def prefixOf {n w : ℕ} (y : Fin (n * (w + 1)) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i j => y (pos i j.castSucc)

theorem embBot_prefixOf {n w : ℕ} (y : Fin (n * (w + 1)) → Bool) :
    embBot (fun i _ => y (pos i (Fin.last w))) (prefixOf y) = y := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  by_cases h : (j : ℕ) < w
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin w, j = j'.castSucc := ⟨⟨j, h⟩, Fin.ext rfl⟩
    simp [prefixOf]
  · obtain rfl : j = Fin.last w := Fin.ext (by simp; omega)
    simp

/-- `f` does not depend on the bottom bits. -/
def BotIndep {n w : ℕ} (f : BF (n * (w + 1))) : Prop :=
  ∀ y y', prefixOf y = prefixOf y' → f y = f y'

/-- The upper outputs of a sorter do not depend on the bottom bits. -/
theorem upper_botIndep {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) (i : Fin n) (j : Fin w) :
    BotIndep (fun y => F y (pos i j.castSucc)) := by
  intro y y' hp
  have e1 := isSort_upperOut hF (fun i _ => y (pos i (Fin.last w))) (prefixOf y)
  have e2 := isSort_upperOut hF (fun i _ => y' (pos i (Fin.last w))) (prefixOf y)
  have heq := sorted_rearrangement_unique e1.2 e2.2 e1.1 e2.1
  have h := congrFun heq (pos i j)
  simp only [upperOut, ofKeys_pos] at h
  rw [embBot_prefixOf] at h
  rw [hp, embBot_prefixOf] at h
  exact h

theorem botIndep_not {n w : ℕ} {f : BF (n * (w + 1))} :
    BotIndep (fun x => !f x) ↔ BotIndep f := by
  constructor
  · intro h y y' hp; simpa using h y y' hp
  · intro h y y' hp; simp [h y y' hp]

theorem botIndep_norm {n w : ℕ} {f : BF (n * (w + 1))} : BotIndep (norm f) ↔ BotIndep f := by
  rcases norm_cases f with h | h <;> rw [h]
  exact botIndep_not

/-- Disjoint classes add. -/
theorem N_union_of_sep {n w : ℕ} {T D : Finset (BF (n * (w + 1)))}
    (hT : ∀ f ∈ T, BotIndep f) (hD : ∀ f ∈ D, ¬BotIndep f) : N T + N D ≤ N (T ∪ D) := by
  unfold N
  rw [Finset.image_union, Finset.filter_union]
  rw [← Finset.card_union_add_card_inter]
  have : (Finset.filter (fun f => ¬Triv f) (T.image norm) ∩
      Finset.filter (fun f => ¬Triv f) (D.image norm)) = ∅ := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨⟨t, ht, rfl⟩, -⟩ ⟨d, hd, e⟩ -
    exact hD d hd (botIndep_norm.mp (e ▸ botIndep_norm.mpr (hT t ht)))
  rw [this, Finset.card_empty, Nat.add_zero]

/-- **The bottom-level cost** (named hypothesis).  Derive a family `D` over any bottom-independent
base `T`, with all bottom output bits of a sorter as wires of `T ∪ D`.  Then `D` has at least `G`
classes.  The SAT model (`data/core/bottom_free.py`) is the restriction of this to one prefix
pattern per weak order of the prefixes. -/
def BottomLevelCost (n w G : ℕ) : Prop :=
  ∀ (T D : Finset (BF (n * (w + 1)))) (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool),
    IsSort F → (∀ f ∈ T, BotIndep f) → SLo T D →
    (∀ i, IsWire (T ∪ D) (fun z => F z (pos i (Fin.last w)))) → G ≤ N D

/-- Separable at the bottom level. -/
def BotSep {n w : ℕ} (S : Finset (BF (n * (w + 1)))) (T D : Finset (BF (n * (w + 1)))) : Prop :=
  S = T ∪ D ∧ SL T ∧ SLo T D ∧ (∀ f ∈ T, BotIndep f) ∧ (∀ f ∈ D, ¬BotIndep f)

/-- The residual of a separable family: drop the bottom bits of `T`. -/
theorem sep_residual {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) {S T D : Finset (BF (n * (w + 1)))}
    (hW : ∀ p, IsWire S (fun z => F z p)) (hs : BotSep S T D) :
    let e := embBot (n := n) (w := w) (fun _ _ => false)
    SL (T.image (precomp e)) ∧ IsSort (n := n) (w := w) (upperOut F (fun _ _ => false)) ∧
      (∀ p, IsWire (T.image (precomp e)) (fun z => upperOut F (fun _ _ => false) z p)) ∧
      N (T.image (precomp e)) ≤ N T := by
  obtain ⟨rfl, hT, -, -, hDn⟩ := hs
  refine ⟨sl_cmp _ atom_embBot_false hT, isSort_upperOut hF _, ?_, N_cmp_le _ atom_embBot_false T⟩
  intro p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have hG : (fun z => upperOut F (fun _ _ => false) z (pos i j)) =
      precomp (embBot (n := n) (w := w) (fun _ _ => false)) (fun y => F y (pos i j.castSucc)) := by
    funext z; simp [upperOut, precomp]
  rw [hG]
  apply isWire_cmp _ atom_embBot_false
  rcases hW (pos i j.castSucc) with h | h
  · exact Or.inl h
  · rcases Finset.mem_union.mp h with h | h
    · exact Or.inr h
    · exact absurd (upper_botIndep hF i j) (hDn _ h)

/-- **Separable step.** -/
theorem sep_step {n w B G : ℕ} (hB : SortFamBound n w B) (hG : BottomLevelCost n w G)
    {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) {S T D : Finset (BF (n * (w + 1)))}
    (hW : ∀ p, IsWire S (fun z => F z p)) (hs : BotSep S T D) : B + G ≤ N S := by
  obtain ⟨h1, h2, h3, h4⟩ := sep_residual hF hW hs
  have hres := hB _ _ h2 h1 h3
  obtain ⟨rfl, -, hD, hTi, hDn⟩ := hs
  have hcost := hG T D F hF hTi hD (fun i => hW _)
  have := N_union_of_sep hTi hDn
  omega

/-- **OPEN.** The step for families with cancellation gates at the bottom level, i.e. families
that are not separable there.  Together with `sep_step` it is exactly the width step. -/
def CancelStepOpen (n w G : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound n w B →
    ∀ (S : Finset (BF (n * (w + 1)))) (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool),
      IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      (¬∃ T D, BotSep S T D) → B + G ≤ N S

theorem sortFamBound_succ_of_cancel {n w B G : ℕ} (hB : SortFamBound n w B)
    (hG : BottomLevelCost n w G) (hC : CancelStepOpen n w G) :
    SortFamBound n (w + 1) (B + G) := by
  intro S F hF hS hW
  by_cases h : ∃ T D, BotSep S T D
  · obtain ⟨T, D, hs⟩ := h
    exact sep_step hB hG hF hW hs
  · exact hC B hB S F hF hS hW h

/-- Separable at every level. -/
def FullSep (n : ℕ) : (w : ℕ) → Finset (BF (n * w)) → Prop
  | 0, _ => True
  | w + 1, S => ∃ T D, BotSep S T D ∧
      FullSep n w (T.image (precomp (embBot (n := n) (w := w) (fun _ _ => false))))

/-- Lower bound for sorter families separable at every level. -/
def SepFamBound (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) → FullSep n w S → B ≤ N S

theorem sepFamBound_of_sortFamBound {n w B : ℕ} (h : SortFamBound n w B) : SepFamBound n w B :=
  fun S F hF hS hW _ => h S F hF hS hW

theorem sepFamBound_succ {n w B G : ℕ} (hB : SepFamBound n w B) (hG : BottomLevelCost n w G) :
    SepFamBound n (w + 1) (B + G) := by
  intro S F hF hS hW hsep
  obtain ⟨T, D, hs, hrest⟩ := hsep
  obtain ⟨h1, h2, h3, h4⟩ := sep_residual hF hW hs
  have hres := hB _ _ h2 h1 h3 hrest
  obtain ⟨rfl, -, hD, hTi, hDn⟩ := hs
  have hcost := hG T D F hF hTi hD (fun i => hW _)
  have := N_union_of_sep hTi hDn
  omega

/-- **OPEN (SAT only).** The three-key bottom level costs 8 (prefix width `w ≥ 2`). -/
def BottomLevelEight : Prop := ∀ w : ℕ, 2 ≤ w → BottomLevelCost 3 w 8

/-- **OPEN (SAT only).** The two-key bottom level costs 5 (prefix width `w ≥ 2`). -/
def BottomLevelFive : Prop := ∀ w : ℕ, 2 ≤ w → BottomLevelCost 2 w 5

/-- Level-separable three-key sorters need `8w - 2` (`w ≥ 2`), given only `BottomLevelEight`. -/
theorem sepFamBound_three (H : BottomLevelEight) {w : ℕ} (hw : 2 ≤ w) :
    SepFamBound 3 w (8 * w - 2) := by
  induction w, hw using Nat.le_induction with
  | base => exact sepFamBound_of_sortFamBound sortFamBound_three_two_fourteen
  | succ v hv ih =>
    have := sepFamBound_succ ih (H v hv)
    rwa [show 8 * v - 2 + 8 = 8 * (v + 1) - 2 by omega] at this

/-- Level-separable two-key sorters need `5w - 2` (`w ≥ 2`), given only `BottomLevelFive`. -/
theorem sepFamBound_two (H : BottomLevelFive) {w : ℕ} (hw : 2 ≤ w) :
    SepFamBound 2 w (5 * w - 2) := by
  induction w, hw using Nat.le_induction with
  | base => exact sepFamBound_of_sortFamBound (by simpa using sortFamBound_two_4w (w := 2) le_rfl)
  | succ v hv ih =>
    have := sepFamBound_succ ih (H v hv)
    rwa [show 5 * v - 2 + 5 = 5 * (v + 1) - 2 by omega] at this

end SortVsCheck
