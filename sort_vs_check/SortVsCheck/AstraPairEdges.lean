module

public import SortVsCheck.AstraPairParents
public import SortVsCheck.AstraPairReaders

@[expose] public section
namespace SortVsCheck
open scoped Classical
variable {m : ℕ} {L : List (BF m)}

/-- One choice of two distinct parents at every position. -/
structure PairWiring (L : List (BF m)) where
  left : Fin L.length → Fin m ⊕ BF m
  right : Fin L.length → Fin m ⊕ BF m
  op : Fin L.length → Bool → Bool → Bool
  distinct : ∀ i, left i ≠ right i
  earlierL : ∀ i, pairAvailable (L.take i.val) (left i)
  earlierR : ∀ i, pairAvailable (L.take i.val) (right i)
  gate : ∀ i, L[i.val] = fun z => op i (pairParentVal (left i) z) (pairParentVal (right i) z)
  charge : ∀ i t, left i = .inl t ∨ right i = .inl t →
    norm L[i.val] ∈ RK (fun j => j = t) L

theorem pairWiring_exists (ho : SLOrder L) (hn : (L.map norm).Nodup)
    (ht : ∀ f ∈ L, ¬Triv f) : Nonempty (PairWiring L) := by
  have parents := fun i : Fin L.length => normalized_gate_parents ho hn
    (List.getElem?_eq_getElem i.isLt) (ht _ (List.getElem_mem i.isLt))
  choose p q op h using parents
  exact ⟨⟨p,q,op,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
    fun i => (h i).2.2.2.1,fun i => (h i).2.2.2.2⟩⟩

/-- Distinctness makes each position in this set contribute exactly one edge. -/
noncomputable def PairWiring.users (W : PairWiring L) (p : Fin m ⊕ BF m) :=
  Finset.univ.filter fun i => W.left i = p ∨ W.right i = p

theorem PairWiring.raw_le (W : PairWiring L) (hn : (L.map norm).Nodup) (t : Fin m) :
    (W.users (.inl t)).card ≤ (RK (fun j => j = t) L).card := by
  apply Finset.card_le_card_of_injOn (fun i : Fin L.length => norm L[i.val])
  · exact fun i hi => W.charge i t (Finset.mem_filter.mp hi).2
  · intro i _ j _ he
    have h := List.nodup_iff_injective_getElem.mp hn
    have eq := @h ⟨i.val,by simp⟩ ⟨j.val,by simp⟩
      (by simpa using he)
    exact Fin.ext (congrArg (@Fin.val (L.map norm).length) eq)

theorem PairWiring.raw_nonempty (W : PairWiring L) {t : Fin m} {f : BF m}
    (hf : f ∈ L) (hd : ¬IndepOf t f) : (W.users (.inl t)).Nonempty := by
  let P (i : ℕ) := ∃ g, L[i]? = some g ∧ ¬IndepOf t g
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
  have hex : ∃ i, P i := ⟨j,f,hj,hd⟩
  obtain ⟨g,hg,hdep⟩ := Nat.find_spec hex
  obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hg
  let i : Fin L.length := ⟨Nat.find hex,hlt⟩
  have independent (p : Fin m ⊕ BF m) (hp : pairAvailable (L.take i.val) p)
      (hne : p ≠ .inl t) : IndepOf t (pairParentVal p) := by
    cases p with
    | inl s =>
      have hs : s ≠ t := fun h => hne (by rw [h])
      intro z c
      exact upd_ne hs _ _
    | inr w =>
      obtain ⟨k,hk,hw⟩ := exists_getElem?_of_mem_take (show w ∈ L.take i.val from hp)
      by_contra hh
      exact Nat.find_min hex hk ⟨w,hw,hh⟩
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  by_contra h
  obtain ⟨hl,hr⟩ := not_or.mp h
  apply hdep
  change IndepOf t L[i.val]
  rw [W.gate i]
  intro z c
  simp only [independent _ (W.earlierL i) hl z c, independent _ (W.earlierR i) hr z c]

theorem canonicalTwoPair_raw_edges {A : List (BF 5)} (W : PairWiring A)
    (hn : (A.map norm).Nodup) (hs : SL A.toFinset) (hf : canonicalTwoPair ∈ A)
    (hN : N A.toFinset ≤ 7) (t : Fin 5) :
    1 ≤ (W.users (.inl t)).card ∧ (W.users (.inl t)).card ≤ 2 := by
  have hw : IsWire A.toFinset canonicalTwoPair := Or.inr (List.mem_toFinset.mpr hf)
  exact ⟨Finset.card_pos.mpr (W.raw_nonempty hf (canonicalTwoPair_essential t)),
    (W.raw_le hn t).trans (canonicalTwoPair_readers_le_two A hs hw hN t)⟩

end SortVsCheck
