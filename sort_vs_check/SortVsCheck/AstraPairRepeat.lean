module

public import SortVsCheck.AstraPairLive

@[expose] public section
namespace SortVsCheck.PairWiring
open scoped Classical

variable {L : List (BF 5)} (W : PairWiring L) {o : Fin L.length}
  {A : Finset (Fin L.length)}

/-- The first selected gate that distinguishes two assignments must read
a coordinate on which they differ. -/
theorem distinguishing_gate (ha : W.ClosedAt o A) {x y : Fin 5 → Bool}
    (hd : L.get o x ≠ L.get o y) :
    ∃ i ∈ A, L.get i x ≠ L.get i y ∧ ∃ t, x t ≠ y t ∧ i ∈ W.users (.inl t) := by
  let D := A.filter fun i => L.get i x ≠ L.get i y
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image D Fin.val
    ⟨o,Finset.mem_filter.mpr ⟨ha.1,hd⟩⟩
  obtain ⟨hia,hne⟩ := Finset.mem_filter.mp hi
  refine ⟨i,hia,hne,?_⟩
  by_contra h
  have same (p : Fin 5 ⊕ BF 5) (hp : pairAvailable (L.take i.val) p)
      (hu : i ∈ W.users p) : pairParentVal p x = pairParentVal p y := by
    cases p with
    | inl t => exact Classical.byContradiction fun ht => h ⟨t,ht,hu⟩
    | inr w =>
      obtain ⟨k,hk,hw⟩ := exists_getElem?_of_mem_take (show w ∈ L.take i.val from hp)
      obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hw
      let j : Fin L.length := ⟨k,hlt⟩
      by_contra hh
      exact hk.not_ge (hmin j (Finset.mem_filter.mpr ⟨ha.2 i hia j hu,hh⟩))
  apply hne
  change L[i.val] x = L[i.val] y
  rw [W.gate i]
  simp only [same _ (W.earlierL i) (by simp [users]),same _ (W.earlierR i) (by simp [users])]

private theorem collision (op : Bool → Bool → Bool) :
    ∃ a b d e c : Bool, op a b = op d e ∧
      (if c then a || b else a && b) ≠ (if c then d || e else d && e) := by
  by_cases h : op false false = op false true
  · exact ⟨false,false,false,true,true,h,by decide⟩
  by_cases g : op false true = op true true
  · exact ⟨false,true,true,true,false,g,by decide⟩
  exact ⟨false,false,true,true,true,by
    cases h₁ : op false false <;> cases h₂ : op false true <;>
      cases h₃ : op true true <;> simp_all,by decide⟩

theorem first_gate_repeat (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair) :
    ∃ i ∈ A, (∀ j ∈ A, i.val ≤ j.val) ∧
      ∃ t, i ∈ W.users (.inl t) ∧ 2 ≤ W.uses A (.inl t) := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image A Fin.val ⟨o,ha.1⟩
  have raw (r : Fin 5 ⊕ BF 5) (hr : pairAvailable (L.take i.val) r)
      (hu : i ∈ W.users r) : ∃ t, r = .inl t := by
    cases r with
    | inl t => exact ⟨t,rfl⟩
    | inr w =>
      obtain ⟨k,hk,hw⟩ := exists_getElem?_of_mem_take (show w ∈ L.take i.val from hr)
      obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hw
      let j : Fin L.length := ⟨k,hlt⟩
      exact (hk.not_ge (hmin j (ha.2 i hi j hu))).elim
  obtain ⟨p,hp⟩ := raw _ (W.earlierL i) (by simp [users])
  obtain ⟨q,hq⟩ := raw _ (W.earlierR i) (by simp [users])
  have hpq : p ≠ q := fun e => W.distinct i (by rw [hp,hq,e])
  obtain ⟨t,z,_,_,hw⟩ := canonicalTwoPair_majority_witness p q hpq
  obtain ⟨a,b,d,e,c,he,hd⟩ := collision (W.op i)
  let row (u v : Bool) (s : Fin 5) :=
    if s = p then u else if s = q then v else if s = t then c else z s
  have diff : L.get o (row a b) ≠ L.get o (row d e) := by
    rw [ho]; unfold row; rw [hw,hw]; exact hd
  have same : L.get i (row a b) = L.get i (row d e) := by
    simp [List.get_eq_getElem,W.gate i,hp,hq,pairParentVal,row,Ne.symm hpq,he]
  obtain ⟨j,hj,hne,s,hs,huser⟩ := W.distinguishing_gate ha diff
  have hij : i ≠ j := by rintro rfl; exact hne same
  have his : i ∈ W.users (.inl s) := by
    by_cases h : s = p
    · simp [users,h,hp]
    by_cases k : s = q
    · simp [users,k,hq]
    exact (hs (by simp [row,h,k])).elim
  refine ⟨i,hi,hmin,s,his,?_⟩
  exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,his⟩,
    j,Finset.mem_filter.mpr ⟨hj,huser⟩,hij⟩

theorem shared_excess_le_two (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hn : L.Nodup) (hlen : L.length ≤ 7)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j))) :
    (∑ j ∈ A, (W.uses A (.inr (L.get j)) - 1)) ≤ 2 := by
  have hb := W.live_budget ha hn hl (fun t => by rw [ho]; exact canonicalTwoPair_essential t)
  obtain ⟨_,_,_,t,_,ht⟩ := W.first_gate_repeat ha ho
  have hr : W.uses A (.inl t) - 1 ≤ ∑ s : Fin 5, (W.uses A (.inl s) - 1) :=
    Finset.single_le_sum (f := fun s => W.uses A (.inl s) - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have hc : A.card ≤ L.length := by simpa using Finset.card_le_univ A
  omega

end SortVsCheck.PairWiring
