module

public import SortVsCheck.AstraPairExtract

@[expose] public section
namespace SortVsCheck.PairWiring
open scoped Classical
variable {m : ℕ} {L : List (BF m)} (W : PairWiring L)

theorem weighted_edges (w : Labels m → ℕ) {o : Fin L.length} {A : Finset (Fin L.length)}
    (ha : W.ClosedAt o A) (hn : L.Nodup) :
    (∑ t : Fin m, W.uses A (.inl t) * w (.inl t)) + (∑ j ∈ A, W.uses A (.inr (L.get j)) * w (.inr (L.get j))) =
      ∑ i ∈ A, (w (W.left i) + w (W.right i)) := by
  have count (i : Fin L.length) (hi : i ∈ A) (p : Fin m ⊕ BF m)
      (hp : pairAvailable (L.take i.val) p) (hu : i ∈ W.users p) :
      (∑ t : Fin m, if p = .inl t then w p else 0) +
      (∑ j ∈ A, if p = .inr (L.get j) then w p else 0) = w p := by
    cases p with
    | inl t => simp
    | inr g =>
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take
        (show g ∈ L.take i.val from hp))
      have hk := ha.2 i hi k hu
      simp only [Sum.inr.injEq, hn.get_inj_iff]
      simp [hk]
  have splitEdge (p : Fin m ⊕ BF m) : W.uses A p * w p =
      ∑ i ∈ A, ((if W.left i = p then w (W.left i) else 0) + (if W.right i = p then w (W.right i) else 0)) := by
    unfold uses
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have := W.distinct i
    simp only [users,Finset.mem_filter,Finset.mem_univ,true_and]
    split_ifs <;> grind
  simp_rw [splitEdge]
  rw [Finset.sum_comm, Finset.sum_comm (s := A) (t := A), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := count i hi _ (W.earlierL i) (by simp [users])
  have hr := count i hi _ (W.earlierR i) (by simp [users])
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  omega

/-- Inline all single-use gates outside R. Across the remaining formulas
each input or cut label is read exactly as often as it is used directly. -/
theorem extract_balance {o : Fin L.length} {A R : Finset (Fin L.length)}
    (ha : W.ClosedAt o A) (hn : L.Nodup) (hr : R ⊆ A)
    (hu : ∀ j ∈ A \ R, W.uses A (.inr (L.get j)) = 1) :
    ∃ G : Fin L.length → PairFormula (Labels m),
      (∀ i z, (G i).eval (fun p => pairParentVal p z) = L.get i z) ∧
      ∀ x : Labels m, (∑ i ∈ R, (G i).reads x) =
        if (∀ j ∈ R, x ≠ .inr (L.get j)) ∧ (∀ t, x ≠ .inl t)
        then 0 else W.uses A x := by
  obtain ⟨F,hraw,hcut,hinline,he⟩ := W.extract hn (R.image L.get)
  refine ⟨W.gateForm F,he,?_⟩
  intro x
  let cost (i : Fin L.length) := (W.gateForm F i).reads x
  let w (p : Labels m) := (F p).reads x
  let c (i : Fin L.length) := W.uses A (.inr (L.get i)) * w (.inr (L.get i))
  have hc : (∑ i ∈ A \ R, c i) = ∑ i ∈ A \ R, cost i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hnot : L.get i ∉ R.image L.get := by
      intro hm
      obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_sdiff.mp hi).2 (hn.get_inj_iff.mp heq ▸ hj)
    unfold c w cost
    rw [hu i hi,hinline i hnot,one_mul]
  have total := W.weighted_edges w ha hn
  change (∑ t : Fin m, W.uses A (.inl t) * w (.inl t)) + (∑ i ∈ A, c i) =
    ∑ i ∈ A, cost i at total
  rw [← Finset.sum_sdiff hr (f := c),← Finset.sum_sdiff hr (f := cost),hc] at total
  have balance : (∑ i ∈ R, cost i) = (∑ t : Fin m, W.uses A (.inl t) * w (.inl t)) +
      ∑ i ∈ R, c i := by omega
  rw [show (∑ i ∈ R, (W.gateForm F i).reads x) = _ from balance]
  have cut : (∑ i ∈ R, c i) =
      ∑ i ∈ R, if x = .inr (L.get i) then W.uses A x else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold c w
    rw [hcut _ (Finset.mem_image_of_mem L.get hi),PairFormula.reads]
    split <;> simp_all only [mul_zero,mul_one]
  rw [cut]
  unfold w
  simp_rw [hraw,PairFormula.reads]
  cases x with
  | inl t => simp
  | inr g =>
    by_cases hg : ∃ i ∈ R, g = L.get i
    · obtain ⟨i,hi,rfl⟩ := hg
      simp only [Sum.inr.injEq,hn.get_inj_iff]
      simp [hi]
      intro h; exact (h i hi rfl).elim
    · push Not at hg
      simp only [Sum.inr.injEq]
      rw [Finset.sum_eq_zero (s := R) (by intro i hi; rw [ite_eq_right (hg i hi)])]
      simp [-List.get_eq_getElem]
      intro i hi e; exact (hg i hi e).elim

end SortVsCheck.PairWiring
