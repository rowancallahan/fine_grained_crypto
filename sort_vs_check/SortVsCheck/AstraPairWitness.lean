module

public import SortVsCheck.AstraPairCoverage

@[expose] public section

namespace SortVsCheck

/-- The row realizes the AND cofactor when the selector is false and the
OR cofactor when it is true. -/
def RealizesPairCofactor {ι : Type*} (G : Bool → Bool → Bool)
    (A B C : ι → Bool → Bool) (r : ι) (t : Bool) : Prop :=
  ∀ p q, C r (G (A r p) (B r q)) = if t then p || q else p && q

private theorem bool_injective_eq_of_false_eq {f g : Bool → Bool}
    (hf : Function.Injective f) (hg : Function.Injective g) (he : f false = g false) :
    f = g := by
  have hn₁ : f false ≠ f true := fun e => Bool.noConfusion (hf e)
  have hn₂ : g false ≠ g true := fun e => Bool.noConfusion (hg e)
  funext b
  cases b
  · exact he
  · cases h₀ : f false <;> cases h₁ : f true <;> cases h₂ : g true <;> simp_all

private theorem bool_bijections_eq_of_ne {f g k : Bool → Bool}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hk : Function.Bijective k)
    (hfk : f ≠ k) (hgk : g ≠ k) : f = g := by
  have h₁ : f false ≠ k false := fun he => hfk (bool_injective_eq_of_false_eq hf.1 hk.1 he)
  have h₂ : g false ≠ k false := fun he => hgk (bool_injective_eq_of_false_eq hg.1 hk.1 he)
  apply bool_injective_eq_of_false_eq hf.1 hg.1
  cases h₀ : k false <;> cases h₃ : f false <;> cases h₄ : g false <;> simp_all

private theorem majority_contexts_extract {ι : Type*} {G : Bool → Bool → Bool}
    {A B C : ι → Bool → Bool} {r o : ι}
    (hr : RealizesPairCofactor G A B C r false)
    (ho : RealizesPairCofactor G A B C o true) :
    (Function.Bijective (A r) ∧ Function.Bijective (B r) ∧ Function.Bijective (C r)) ∧
    (Function.Bijective (A o) ∧ Function.Bijective (B o) ∧ Function.Bijective (C o)) ∧
    A r ≠ A o ∧ B r ≠ B o ∧ C r ≠ C o := by
  let row (t : Bool) := if t then o else r
  have h := majority_contexts_bijective_change G (A ∘ row) (B ∘ row) (C ∘ row) (by
    intro t p q
    cases t
    · exact hr p q
    · exact ho p q)
  exact ⟨h.1 false,h.1 true,h.2⟩

private theorem majority_contexts_for_rows {ι : Type*}
    {G : Bool → Bool → Bool} {A B C : ι → Bool → Bool} {r o : ι} {t : Bool}
    (hr : RealizesPairCofactor G A B C r t)
    (ho : RealizesPairCofactor G A B C o (!t)) :
    (Function.Bijective (A r) ∧ Function.Bijective (B r) ∧ Function.Bijective (C r)) ∧
    (Function.Bijective (A o) ∧ Function.Bijective (B o) ∧ Function.Bijective (C o)) ∧
    A r ≠ A o ∧ B r ≠ B o ∧ C r ≠ C o := by
  cases t with
  | false =>
    exact majority_contexts_extract (A := A) (B := B) (C := C) hr ho
  | true =>
    obtain ⟨hb,ha,hA,hB,hC⟩ := majority_contexts_extract (A := A) (B := B) (C := C) ho hr
    exact ⟨ha,hb,Ne.symm hA,Ne.symm hB,Ne.symm hC⟩

/-- In the presence of an opposite witness, rows realizing the same
cofactor have identical contexts. -/
theorem majority_contexts_same_cofactor {ι : Type*}
    {G : Bool → Bool → Bool} {A B C : ι → Bool → Bool} {r r' o : ι} {t : Bool}
    (hr : RealizesPairCofactor G A B C r t)
    (hr' : RealizesPairCofactor G A B C r' t)
    (ho : RealizesPairCofactor G A B C o (!t)) :
    A r = A r' ∧ B r = B r' ∧ C r = C r' := by
  obtain ⟨⟨hA,hB,hC⟩,⟨hoA,hoB,hoC⟩,hnA,hnB,hnC⟩ := majority_contexts_for_rows hr ho
  obtain ⟨⟨hA',hB',hC'⟩,_,hnA',hnB',hnC'⟩ := majority_contexts_for_rows hr' ho
  exact ⟨bool_bijections_eq_of_ne hA hA' hoA hnA hnA',
    bool_bijections_eq_of_ne hB hB' hoB hnB hnB',
    bool_bijections_eq_of_ne hC hC' hoC hnC hnC'⟩

/-- Separate matches to arbitrary witness rows suffice for nonzero mixed
derivative, provided both cofactor types occur. -/
theorem majority_contexts_arbitrary_coverage {ι : Type*}
    (G : Bool → Bool → Bool) (A B C : ι → Bool → Bool)
    (witness : Bool → ι) (hw : ∀ t, RealizesPairCofactor G A B C (witness t) t)
    (r : ι)
    (hA : ∃ t u, RealizesPairCofactor G A B C u t ∧ A r = A u)
    (hB : ∃ t u, RealizesPairCofactor G A B C u t ∧ B r = B u)
    (hC : ∃ t u, RealizesPairCofactor G A B C u t ∧ C r = C u) :
    boolMixed (fun p q => C r (G (A r p) (B r q))) = true := by
  obtain ⟨a,u,hu,hua⟩ := hA
  obtain ⟨b,v,hv,hvb⟩ := hB
  obtain ⟨c,w,hw',hwc⟩ := hC
  exact majority_contexts_coverage G A B C witness hw r
    ⟨a,hua.trans (majority_contexts_same_cofactor hu (hw a) (hw (!a))).1⟩
    ⟨b,hvb.trans (majority_contexts_same_cofactor hv (hw b) (hw (!b))).2.1⟩
    ⟨c,hwc.trans (majority_contexts_same_cofactor hw' (hw c) (hw (!c))).2.2⟩

end SortVsCheck
