module

public import SortVsCheck.AstraPairEdges

@[expose] public section
namespace SortVsCheck.PairWiring
open scoped Classical
variable {m : ℕ} {L : List (BF m)} (W : PairWiring L)

/-- Keep the output and close the selected positions under gate parents. -/
def ClosedAt (o : Fin L.length) (A : Finset (Fin L.length)) : Prop :=
  o ∈ A ∧ ∀ i ∈ A, ∀ j : Fin L.length, i ∈ W.users (.inr (L.get j)) → j ∈ A

theorem exists_live (o : Fin L.length) :
    ∃ A, W.ClosedAt o A ∧
      ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)) := by
  let C := Finset.univ.filter (W.ClosedAt o)
  have hc : C.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image C Finset.card hc
  have ha := (Finset.mem_filter.mp hA).2
  refine ⟨A,ha,?_⟩
  intro j hj hjo
  by_contra h
  apply (Finset.card_erase_lt_of_mem hj).not_ge
  apply hmin
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_erase.mpr ⟨Ne.symm hjo,ha.1⟩,?_⟩
  intro i hi k hk
  have hi' := (Finset.mem_erase.mp hi).2
  exact Finset.mem_erase.mpr ⟨fun e => h ⟨i,hi',e ▸ hk⟩,ha.2 i hi' k hk⟩

/-- A live output depending on t needs a direct read within the selected gates. -/
theorem live_raw {o : Fin L.length} {A : Finset (Fin L.length)}
    (ha : W.ClosedAt o A) {t : Fin m} (hd : ¬IndepOf t (L.get o)) :
    ∃ i ∈ A, i ∈ W.users (.inl t) := by
  let D := A.filter fun i => ¬IndepOf t (L.get i)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image D Fin.val
    ⟨o,Finset.mem_filter.mpr ⟨ha.1,hd⟩⟩
  obtain ⟨hia,hdep⟩ := Finset.mem_filter.mp hi
  have independent (p : Fin m ⊕ BF m) (hp : pairAvailable (L.take i.val) p)
      (hu : i ∈ W.users p) (hne : p ≠ .inl t) : IndepOf t (pairParentVal p) := by
    cases p with
    | inl s =>
      have hs : s ≠ t := fun h => hne (by rw [h])
      intro z c
      exact upd_ne hs _ _
    | inr w =>
      obtain ⟨k,hk,hw⟩ := exists_getElem?_of_mem_take (show w ∈ L.take i.val from hp)
      obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hw
      let j : Fin L.length := ⟨k,hlt⟩
      by_contra hh
      exact hk.not_ge (hmin j (Finset.mem_filter.mpr ⟨ha.2 i hia j hu,hh⟩))
  refine ⟨i,hia,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  by_contra h
  obtain ⟨hl,hr⟩ := not_or.mp h
  have el := independent _ (W.earlierL i) (by simp [users]) hl
  have er := independent _ (W.earlierR i) (by simp [users]) hr
  apply hdep
  change IndepOf t L[i.val]
  rw [W.gate i]
  intro z c
  simp only [el z c,er z c]

noncomputable def uses (A : Finset (Fin L.length)) (p : Fin m ⊕ BF m) :=
  (A.filter fun i => i ∈ W.users p).card

theorem live_edges {o : Fin L.length} {A : Finset (Fin L.length)}
    (ha : W.ClosedAt o A) (hn : L.Nodup) :
    (∑ t : Fin m, W.uses A (.inl t)) + (∑ j ∈ A, W.uses A (.inr (L.get j))) =
      A.card * 2 := by
  have count (i : Fin L.length) (hi : i ∈ A) (p : Fin m ⊕ BF m)
      (hp : pairAvailable (L.take i.val) p) (hu : i ∈ W.users p) :
      (∑ t : Fin m, if p = .inl t then 1 else 0) +
      (∑ j ∈ A, if p = .inr (L.get j) then 1 else 0) = 1 := by
    cases p with
    | inl t => simp
    | inr g =>
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take
        (show g ∈ L.take i.val from hp))
      have hk := ha.2 i hi k hu
      simp only [Sum.inr.injEq, hn.get_inj_iff]
      simp [hk]
  have splitEdge (p : Fin m ⊕ BF m) : W.uses A p =
      ∑ i ∈ A, ((if W.left i = p then 1 else 0) + (if W.right i = p then 1 else 0)) := by
    unfold uses
    rw [← Nat.cast_id (A.filter (fun i => i ∈ W.users p)).card, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    have := W.distinct i
    simp only [users,Finset.mem_filter,Finset.mem_univ,true_and]
    split_ifs <;> grind
  simp_rw [splitEdge]
  rw [Finset.sum_comm, Finset.sum_comm (s := A) (t := A), ← Finset.sum_add_distrib]
  conv_rhs => rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := count i hi _ (W.earlierL i) (by simp [users])
  have hr := count i hi _ (W.earlierR i) (by simp [users])
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  omega

/-- Extra raw reads and gate uses beyond the first compete for the same budget. -/
theorem live_budget {o : Fin L.length} {A : Finset (Fin L.length)}
    (ha : W.ClosedAt o A) (hn : L.Nodup)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)))
    (hd : ∀ t, ¬IndepOf t (L.get o)) :
    (∑ t : Fin m, (W.uses A (.inl t) - 1)) +
    (∑ j ∈ A, (W.uses A (.inr (L.get j)) - 1)) + m ≤ A.card + 1 := by
  have raw : (∑ t : Fin m, (W.uses A (.inl t) - 1)) + m =
      ∑ t : Fin m, W.uses A (.inl t) := by
    have card : (∑ _ : Fin m, (1 : ℕ)) = m := by simp
    conv_lhs => rhs; rw [← card]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    obtain ⟨i,hi,hu⟩ := W.live_raw ha (hd t)
    have pos : 0 < W.uses A (.inl t) := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hu⟩⟩
    omega
  have gates : (∑ j ∈ A, (W.uses A (.inr (L.get j)) - 1)) + A.card ≤
      (∑ j ∈ A, W.uses A (.inr (L.get j))) + 1 := by
    have one : (∑ j ∈ A, if o = j then 1 else 0) = 1 := by simp [ha.1]
    have card : (∑ _ ∈ A, (1 : ℕ)) = A.card := by simp
    rw [← card, ← one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : o = j
    · rw [ite_eq_left h]; omega
    · obtain ⟨i,hi,hu⟩ := hl j hj (Ne.symm h)
      have pos : 0 < W.uses A (.inr (L.get j)) :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hu⟩⟩
      omega
  have := W.live_edges ha hn
  omega

end SortVsCheck.PairWiring
