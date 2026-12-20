module

public import SortVsCheck.AstraPairFirstCone

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- A nontrivial first cone with only one potential repeated input is
one signed XOR. Its repeated input is also in the downstream support. -/
theorem canonicalTwoPair_first_cone_xor
    (f : PairFormula (Fin 5)) (E : Finset (Fin 5))
    (D : (Fin 5 → Bool) → Bool → Bool)
    (hsupport : ∀ z w, (∀ i ∈ E, z i = w i) → D z = D w)
    (hcompute : ∀ z, D z (f.eval z) = canonicalTwoPair z)
    (x : Fin 5) (hnt : ¬Triv (fun z => f.eval z))
    (hreads : ∀ i, f.reads i + (if i ∈ E then 1 else 0) ≤ if i = x then 2 else 1) :
    ∃ (s : Fin 5) (k : Bool), s ≠ x ∧ s ∉ E ∧ x ∈ E ∧ f.gateCount = 1 ∧
      ∀ z, f.eval z = xor k (xor (z x) (z s)) := by
  obtain ⟨s,hs,hsone,hsE,hzero,⟨G,hG⟩,_⟩ :=
    canonicalTwoPair_first_cone_support f E D hsupport hcompute x hnt hreads
  obtain ⟨t,z,hxt,hst,hw⟩ := canonicalTwoPair_majority_witness x s hs.symm
  let row (a b c : Bool) (i : Fin 5) :=
    if i = x then a else if i = s then b else if i = t then c else z i
  have hrow (a b c : Bool) :
      D (row a b c) (G a b) = if c then a || b else a && b := by
    have hh := hcompute (row a b c)
    rw [hG] at hh
    simpa [row,hs] using hh.trans (hw a b c)
  have hGdiff (a : Bool) : G a false ≠ G a true := by
    intro he
    have hd : D (row a false (!a)) = D (row a true (!a)) := by
      apply hsupport
      intro i hi
      have hi' : i ≠ s := fun e => hsE (e ▸ hi)
      simp [row,hi']
    have h₀ := hrow a false (!a)
    have h₁ := hrow a true (!a)
    rw [hd,he,h₁] at h₀
    cases a <;> simp at h₀
  have hGxor (a b : Bool) : G a b = xor (G a false) b := by
    cases b
    · simp
    · have hn := hGdiff a
      cases h₀ : G a false <;> cases h₁ : G a true <;> simp_all
  have hdiff : G false false ≠ G true false := by
    intro he
    have hconst (a : Bool) : G a false = G false false := by
      cases a
      · rfl
      · exact he.symm
    have hf : (fun z => f.eval z) = fun z => xor (G false false) (z s) := by
      funext w
      rw [hG,hGxor,hconst]
    apply hnt
    rw [hf]
    exact Or.inr ⟨s,G false false,rfl⟩
  let k := G false false
  have htable (a b : Bool) : G a b = xor k (xor a b) := by
    rw [hGxor]
    have he : G a false = xor k a := by
      cases a
      · simp [k]
      · unfold k
        cases h₀ : G false false <;> cases h₁ : G true false <;> simp [h₀,h₁] at hdiff ⊢
    rw [he,Bool.xor_assoc]
  have hxE : x ∈ E := by
    by_contra hn
    have hd : D (row false false false) = D (row true true false) := by
      apply hsupport
      intro i hi
      have hix : i ≠ x := fun e => hn (e ▸ hi)
      have his : i ≠ s := fun e => hsE (e ▸ hi)
      simp [row,hix,his]
    have h₀ := hrow false false false
    have h₁ := hrow true true false
    rw [htable,hd] at h₀
    rw [htable] at h₁
    simp at h₀ h₁
    rw [h₀] at h₁
    contradiction
  have hsum : (∑ i, f.reads i) = f.reads x + f.reads s := by
    calc
      (∑ i, f.reads i) =
          (∑ i : Fin 5, ((if i = x then f.reads x else 0) +
            (if i = s then f.reads s else 0))) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hix : i = x
        · subst i; simp [hs.symm]
        by_cases his : i = s
        · subst i; simp [hs]
        · simp [hix,his,hzero i hix his]
      _ = f.reads x + f.reads s := by simp [Finset.sum_add_distrib]
  have hpositive : 0 < f.gateCount := by
    cases f with
    | leaf i => exact (hnt (triv_proj i)).elim
    | gate G a b => simp [PairFormula.gateCount]
  have hbound := hreads x
  simp [hxE] at hbound
  have hcount := f.gateCount_add_one_eq_sum_reads
  refine ⟨s,k,hs,hsE,hxE,by omega,fun w => ?_⟩
  rw [hG,htable]

end SortVsCheck
