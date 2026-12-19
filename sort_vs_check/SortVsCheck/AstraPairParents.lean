module

public import SortVsCheck.TwoKeyCore

@[expose] public section
namespace SortVsCheck
open scoped Classical
variable {m : ℕ}

/-- A parent is a raw input or an earlier gate. -/
def pairParentVal : Fin m ⊕ BF m → BF m
  | .inl t => fun z => z t
  | .inr g => g

def pairAvailable (P : List (BF m)) : Fin m ⊕ BF m → Prop
  | .inl _ => True
  | .inr g => g ∈ P

private theorem freshClass {L : List (BF m)} (hn : (L.map norm).Nodup)
    {i : ℕ} {f : BF m} (hi : L[i]? = some f) :
    ∀ g ∈ L.take i, norm g ≠ norm f := by
  intro g hg he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hg
  rw [List.getElem?_take] at hj
  split at hj
  · have hlt := (List.getElem?_eq_some_iff.mp hi).choose
    apply List.nodup_iff_getElem?_ne_getElem?.mp hn j i ‹j < i› (by simpa using hlt)
    simp [List.getElem?_map,hj,hi,he]
  · contradiction

private theorem noUnary {P : List (BF m)} {f : BF m} (ht : ¬Triv f)
    (hf : ∀ g ∈ P, norm g ≠ norm f) {u : BF m} (hu : Atom u ∨ u ∈ P)
    (s : Bool → Bool) (he : f = fun x => s (u x)) : False := by
  rcases comp_bool s u with ⟨b,hb⟩ | h
  · exact ht (Or.inl ⟨b,he.trans hb⟩)
  rw [← he] at h
  exact hu.elim (fun a => ht ((triv_congr h).mpr (atom_triv a))) (fun a => hf u a h.symm)

private theorem asParent {P : List (BF m)} {f u v : BF m} (ht : ¬Triv f)
    (hf : ∀ g ∈ P, norm g ≠ norm f) (hu : Atom u ∨ u ∈ P) (hv : Atom v ∨ v ∈ P)
    (op : Bool → Bool → Bool) (he : f = fun x => op (u x) (v x)) :
    ∃ p, pairAvailable P p ∧ pairParentVal p = u := by
  rcases hu with (⟨b,rfl⟩ | ⟨t,rfl⟩) | h
  · exact (noUnary ht hf hv (op b) he).elim
  · exact ⟨.inl t,trivial,rfl⟩
  · exact ⟨.inr u,h,rfl⟩

theorem normalized_gate_parents {L : List (BF m)} (ho : SLOrder L)
    (hn : (L.map norm).Nodup) {i : ℕ} {f : BF m} (hi : L[i]? = some f) (ht : ¬Triv f) :
    ∃ (p q : Fin m ⊕ BF m) (op : Bool → Bool → Bool), p ≠ q ∧
      pairAvailable (L.take i) p ∧ pairAvailable (L.take i) q ∧
      f = (fun z => op (pairParentVal p z) (pairParentVal q z)) ∧
      ∀ t, p = .inl t ∨ q = .inl t → norm f ∈ RK (fun j => j = t) L := by
  have hf := freshClass hn hi
  obtain ⟨op,u,v,hu,hv,he⟩ := ho i f hi
  obtain ⟨p,hp,ep⟩ := asParent ht hf hu hv op he
  obtain ⟨q,hq,eq⟩ := asParent ht hf hv hu (fun a b => op b a) he
  refine ⟨p,q,op,?_,hp,hq,by rw [ep,eq,he],?_⟩
  · intro h
    have huv : u = v := ep.symm.trans ((congrArg pairParentVal h).trans eq)
    exact noUnary ht hf hv (fun b => op b b) (by rw [he,huv])
  intro t h
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (List.mem_toFinset.mpr (List.mem_of_getElem? hi)),i,f,hi,rfl,ht,?_,hf⟩
  rcases h with rfl | rfl
  · exact ⟨t,op,false,v,rfl,by rw [he,← ep]; simp [pairParentVal],hv⟩
  · exact ⟨t,fun a b => op b a,false,u,rfl,by rw [he,← eq]; simp [pairParentVal],hu⟩

end SortVsCheck
