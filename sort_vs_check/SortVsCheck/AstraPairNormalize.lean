module

public import SortVsCheck.TwoKeyCore

@[expose] public section
namespace SortVsCheck
open scoped Classical

variable {m : ℕ}

private theorem transferParent {S : Finset (BF m)} {L : List (BF m)}
    (hc : ∀ f, ¬Triv f → (norm f ∈ L.map norm ↔ norm f ∈ S.image norm))
    {u : BF m} (hu : IsWire S u) :
    ∃ (p : BF m) (s : Bool → Bool), IsWire L.toFinset p ∧ u = fun x => s (p x) := by
  by_cases ht : Triv u
  · rcases ht with ⟨b,rfl⟩ | ⟨i,b,rfl⟩
    · exact ⟨_, id, Or.inl (Or.inl ⟨b,rfl⟩), rfl⟩
    · exact ⟨_, xor b, Or.inl (Or.inr ⟨i,rfl⟩), rfl⟩
  have hm := hu.resolve_left (fun h => ht (atom_triv h))
  obtain ⟨p,hp,he⟩ := List.mem_map.mp ((hc u ht).mpr (Finset.mem_image_of_mem norm hm))
  have hw : IsWire L.toFinset p := Or.inr (List.mem_toFinset.mpr hp)
  rcases norm_eq_cases he.symm with h | h
  · exact ⟨p,id,hw,h⟩
  · exact ⟨p,Bool.not,hw,h⟩

private theorem appendGate {L : List (BF m)} (hL : SLOrder L)
    (op : Bool → Bool → Bool) {u v : BF m}
    (hu : IsWire L.toFinset u) (hv : IsWire L.toFinset v) :
    SLOrder (L ++ [fun x => op (u x) (v x)]) := by
  intro i f hi
  by_cases hlt : i < L.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨op', u', v', hu', hv', rfl⟩ := hL i f hi
    refine ⟨op', u', v', ?_, ?_, rfl⟩ <;> simpa [List.take_append_of_le_length hlt.le] using ‹_›
  · have hi' : i = L.length := by
      by_contra hne
      have : L.length < i := by omega
      rw [List.getElem?_append_right (by omega)] at hi
      obtain ⟨k, hk⟩ : ∃ k, i - L.length = k + 1 := ⟨i - L.length - 1, by omega⟩
      rw [hk] at hi
      simp at hi
    subst hi'
    rw [List.getElem?_append_right (by omega)] at hi
    simp at hi
    subst hi
    refine ⟨op, u, v, ?_, ?_, rfl⟩
    · simpa [IsWire] using hu
    · simpa [IsWire] using hv

/-- Choose the requested representative for its class, absorbing signs into gates. -/
theorem sl_normalize_target (target : BF m) {S : Finset (BF m)} (h : SL S) :
    ∃ L : List (BF m), SLOrder L ∧ SL L.toFinset ∧ (L.map norm).Nodup ∧
      (∀ f ∈ L, ¬Triv f) ∧
      (∀ f ∈ L, norm f = norm target → f = target) ∧
      ∀ f, ¬Triv f → (norm f ∈ L.map norm ↔ norm f ∈ S.image norm) := by
  induction h with
  | empty => exact ⟨[], fun i f hi => by simp at hi, SL.empty, by simp, by simp, by simp, by simp⟩
  | @step S op u v _ hu hv ih =>
    obtain ⟨L,ho,hs,hn,ht,hr,hc⟩ := ih
    let g : BF m := fun x => op (u x) (v x)
    by_cases skip : Triv g ∨ norm g ∈ L.map norm
    · refine ⟨L,ho,hs,hn,ht,hr,fun f hf => ?_⟩
      rw [Finset.image_insert, Finset.mem_insert, ← hc f hf]
      refine ⟨Or.inr, ?_⟩
      rintro (he | hm)
      · rcases skip with hg | hg
        · exact (hf ((triv_congr he).mpr hg)).elim
        · exact he.symm ▸ hg
      · exact hm
    obtain ⟨hg,hnew⟩ := not_or.mp skip
    obtain ⟨p,s,hp,ep⟩ := transferParent hc hu
    obtain ⟨q,t,hq,eq⟩ := transferParent hc hv
    have eg : g = fun x => op (s (p x)) (t (q x)) := by unfold g; rw [ep,eq]
    let w := if norm g = norm target then target else g
    have ew : norm w = norm g := by
      unfold w; split
      · exact Eq.symm ‹norm g = norm target›
      · rfl
    obtain ⟨r,er⟩ : ∃ r : Bool → Bool, w = fun x => r (g x) := by
      rcases norm_eq_cases ew with e | e
      · exact ⟨id,e⟩
      · exact ⟨Bool.not,e⟩
    refine ⟨L ++ [w], ?_, ?_, ?_, ?_, ?_, fun f hf => ?_⟩
    · rw [er,eg]; exact appendGate ho (fun a b => r (op (s a) (t b))) hp hq
    · rw [er,eg]; simpa using SL.step (fun a b => r (op (s a) (t b))) p q hs hp hq
    · simp [List.nodup_append, hn, ew]
      intro a ha he
      exact hnew (List.mem_map.mpr ⟨a,ha,he⟩)
    · intro f hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact ht f hm
      · rw [List.mem_singleton.mp hm]
        exact fun h => hg ((triv_congr ew).mp h)
    · intro f hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact hr f hm
      · rw [List.mem_singleton.mp hm, ew]
        exact fun e => ite_eq_left e
    · rw [Finset.image_insert, Finset.mem_insert, ← hc f hf]
      simp [ew, g, or_comm]

/-- Keep the first gate of each nontrivial class, absorbing signs into later gates. -/
theorem sl_normalize_list {S : Finset (BF m)} (h : SL S) :
    ∃ L : List (BF m), SLOrder L ∧ SL L.toFinset ∧ (L.map norm).Nodup ∧
      (∀ f ∈ L, ¬Triv f) ∧
      ∀ f, ¬Triv f → (norm f ∈ L.map norm ↔ norm f ∈ S.image norm) := by
  obtain ⟨L,ho,hs,hn,ht,_,hc⟩ := sl_normalize_target (fun _ => false) h
  exact ⟨L,ho,hs,hn,ht,hc⟩

end SortVsCheck
