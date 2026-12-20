module

public import SortVsCheck.LevelSep

/-!
# The bottom-level cost applies to every family

In any straight-line family, the members failing a predicate are derivable over the members
satisfying it (`slo_filter`).  Take the predicate "independent of the bottom bits".  Then the
bottom-dependent part `D` of every sorter family is derived over its bottom-independent part, with
or without cancellation gates.  So `BottomLevelCost` gives `G ≤ N D` for every sorter family
(`bottom_classes_ge`).  Cancellation affects only the residual side: the bottom-independent part
need not be straight-line on its own.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

theorem slo_mono {n : ℕ} {B B' R : Finset (BF n)} (h : SLo B R) (hB : B ⊆ B') : SLo B' R := by
  induction h with
  | empty => exact SLo.empty
  | step op u v _ hu hv ih =>
    refine SLo.step op u v ih ?_ ?_
    · rcases hu with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hB h))
      · exact Or.inr (Or.inr h)
    · rcases hv with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hB h))
      · exact Or.inr (Or.inr h)

theorem slo_filter {n : ℕ} {S : Finset (BF n)} (hS : SL S) (P : BF n → Prop) :
    SLo (S.filter P) (S.filter fun f => ¬P f) := by
  induction hS with
  | empty => simpa using (SLo.empty : SLo (∅ : Finset (BF n)) ∅)
  | @step S op u v _ hu hv ih =>
    set h : BF n := fun x => op (u x) (v x)
    by_cases hp : P h
    · have e : (insert h S).filter (fun f => ¬P f) = S.filter (fun f => ¬P f) := by
        rw [Finset.filter_insert, if_neg (not_not.mpr hp)]
      rw [e]
      exact slo_mono ih (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    · have e : (insert h S).filter (fun f => ¬P f) = insert h (S.filter (fun f => ¬P f)) := by
        rw [Finset.filter_insert, if_pos hp]
      rw [e]
      have base : S.filter P ⊆ (insert h S).filter P :=
        Finset.filter_subset_filter _ (Finset.subset_insert _ _)
      have lift : ∀ y, IsWire S y → (Atom y ∨ y ∈ (insert h S).filter P ∨
          y ∈ S.filter (fun f => ¬P f)) := by
        rintro y (hy | hy)
        · exact Or.inl hy
        · by_cases py : P y
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy, py⟩))
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hy, py⟩))
      exact SLo.step op u v (slo_mono ih base) (lift u hu) (lift v hv)

theorem filter_union_neg {n : ℕ} (S : Finset (BF n)) (P : BF n → Prop) :
    S.filter P ∪ S.filter (fun f => ¬P f) = S := by
  ext f; by_cases h : P f <;> simp [h]

/-- **Every** sorter family (cancellation allowed) has at least `G` classes depending on the bottom
bits, given the bottom-level cost. -/
theorem bottom_classes_ge {n w G : ℕ} (hG : BottomLevelCost n w G)
    {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) {S : Finset (BF (n * (w + 1)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) :
    G ≤ N (S.filter fun f => ¬BotIndep f) := by
  apply hG (S.filter BotIndep) _ F hF (fun f hf => (Finset.mem_filter.mp hf).2) (slo_filter hS _)
  intro i
  rw [filter_union_neg]
  exact hW _

/-- Hence `N S ≥ N T + G`, where `T` is the bottom-independent part (not necessarily straight-line). -/
theorem N_ge_indep_add {n w G : ℕ} (hG : BottomLevelCost n w G)
    {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) {S : Finset (BF (n * (w + 1)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) :
    N (S.filter BotIndep) + G ≤ N S := by
  have h1 := bottom_classes_ge hG hF hS hW
  have h2 := N_union_of_sep (T := S.filter BotIndep) (D := S.filter fun f => ¬BotIndep f)
    (fun f hf => (Finset.mem_filter.mp hf).2) (fun f hf => (Finset.mem_filter.mp hf).2)
  rw [filter_union_neg] at h2
  omega

end SortVsCheck
