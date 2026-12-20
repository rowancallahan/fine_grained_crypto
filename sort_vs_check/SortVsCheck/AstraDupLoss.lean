module

public import SortVsCheck.AstraDup
public import SortVsCheck.IsolationOne

@[expose] public section
namespace SortVsCheck
open scoped Classical
variable {w : ℕ} {S : Finset (BF (3 * (w+2)))}
  {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}

/-- Classes becoming trivial under duplication, counted up to complement. -/
noncomputable def dupDeaths (S : Finset (BF (3 * (w+2)))) :=
  (S.filter fun f => ¬Triv f ∧ Triv (precomp (dupLead 3 w) f)).image norm

theorem dupLead_rank_loss (hF : IsSort F) (hW : ∀ p, IsWire S (fun z => F z p)) :
    N (S.image (precomp (dupLead 3 w))) + (dupDeaths S).card + 3 ≤ N S := by
  let a (i : Fin 3) := isoPsi F (.inl i)
  let b (i : Fin 3) := fun z => F z (pos i (0 : Fin (w+1)).succ)
  let e := dupLead 3 w
  let K := Finset.univ.image (fun i => norm (a i))
  have na (i) : norm (a i) = a i := by simp [norm,a,isoPsi_zero hF]
  have card : K.card = 3 := by
    have inj : Function.Injective (fun i => norm (a i)) := by
      intro i j h
      change norm (a i) = norm (a j) at h
      rw [na,na] at h
      exact Sum.inl.inj (isoPsi_inj hF h)
    exact (Finset.card_image_of_injective _ inj).trans (by simp)
  have ta (i) : ¬Triv (a i) := isoPsi_nontriv (by decide) hF (.inl i)
  have eq (i) : precomp e (a i) = precomp e (b i) := hF.dupLead_rank i
  have tb (i) : ¬Triv (precomp e (b i)) := by
    have h : precomp e (b i) = isoPsi (dupSort F) (.inl i) := by
      funext z
      simp only [isoPsi,dupSort,ofKeys_pos,precomp,e,b]
    rw [h]
    exact isoPsi_nontriv (by decide) hF.dupSort _
  have dead (f) (hf : norm f ∈ dupDeaths S) : Triv (precomp e f) := by
    obtain ⟨g,hg,h⟩ := Finset.mem_image.mp hf
    exact (triv_congr (cmp_congr e h)).mp (Finset.mem_filter.mp hg).2.2
  have dis : Disjoint (dupDeaths S) K := by
    apply Finset.disjoint_left.mpr
    intro k hd hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact tb i (eq i ▸ dead _ hd)
  have sep (i) : norm (b i) ∉ K := by
    intro hi
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hi
    have z : precomp (emb0n 3 (w+1)) (a j) = fun _ => false := by
      funext x
      exact (hF.top _ j).mpr (by simp)
    have y : precomp (emb0n 3 (w+1)) (b i) = isoPsi (lowSort F) (.inl i) := by
      funext x
      simp only [isoPsi,lowSort,ofKeys_pos,precomp,b]
    have he := cmp_congr (emb0n 3 (w+1)) h
    rw [z,y] at he
    exact isoPsi_nontriv (by decide) hF.lowSort _ ((triv_congr he).mp (Or.inl ⟨false,rfl⟩))
  have hc : (dupDeaths S).card + 3 = (dupDeaths S ∪ K).card := by rw [Finset.card_union_of_disjoint dis,card]
  rw [Nat.add_assoc,hc]
  apply drop_set e (dupLead_atom 3 w)
  · intro k hk
    rcases Finset.mem_union.mp hk with hd | ha
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hd
      exact ⟨g,(Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2.1,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨a i,(hW (pos i 0)).resolve_left (fun h => ta i (atom_triv h)),ta i,rfl⟩
  · intro f _ hf
    rcases Finset.mem_union.mp hf with hd | ha
    · exact Or.inl (dead f hd)
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp ha
    have nt : ¬Triv (b i) := fun ht => tb i (triv_cmp e (dupLead_atom 3 w) ht)
    refine Or.inr ⟨b i,(hW _).resolve_left (fun hh => nt (atom_triv hh)),nt,?_,?_⟩
    · exact fun hm => (Finset.mem_union.mp hm).elim (fun d => tb i (dead _ d)) (sep i)
    · rw [← eq]; exact cmp_congr e h

theorem ExactMaskP.dupDeaths_le_four (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) : (dupDeaths S).card ≤ 4 := by
  have := h.dupLead_loss hF hS hW
  have := dupLead_rank_loss hF hW
  omega

end SortVsCheck
