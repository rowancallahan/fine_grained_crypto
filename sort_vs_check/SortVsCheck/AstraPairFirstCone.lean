module

public import SortVsCheck.AstraPairInside

@[expose] public section

namespace SortVsCheck
open scoped Classical

namespace PairFormula

/-- Number of internal binary gates in the formula tree. -/
def gateCount {ι : Type*} : PairFormula ι → ℕ
  | .leaf _ => 0
  | .gate _ l r => l.gateCount + r.gateCount + 1

theorem gateCount_add_one_eq_sum_reads {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : PairFormula ι) : f.gateCount + 1 = ∑ i, f.reads i := by
  induction f with
  | leaf j =>
    simp [gateCount,reads]
  | gate G l r hl hr =>
    simp only [gateCount,reads,Finset.sum_add_distrib]
    omega

end PairFormula

/-- Under a sole-repeat read budget, a nontrivial formula cone has one
single-read input beside the distinguished input. In particular it
factors through a binary table and has at most two internal gates. -/
theorem canonicalTwoPair_first_cone_support
    (f : PairFormula (Fin 5)) (E : Finset (Fin 5))
    (D : (Fin 5 → Bool) → Bool → Bool)
    (hsupport : ∀ z w, (∀ i ∈ E, z i = w i) → D z = D w)
    (hcompute : ∀ z, D z (f.eval z) = canonicalTwoPair z)
    (x : Fin 5) (hnt : ¬Triv (fun z => f.eval z))
    (hreads : ∀ i, f.reads i + (if i ∈ E then 1 else 0) ≤ if i = x then 2 else 1) :
    ∃ s : Fin 5, s ≠ x ∧ f.reads s = 1 ∧ s ∉ E ∧
      (∀ i, i ≠ x → i ≠ s → f.reads i = 0) ∧
      (∃ G : Bool → Bool → Bool, ∀ z, f.eval z = G (z x) (z s)) ∧
      f.gateCount ≤ 2 := by
  have hsmall (i : Fin 5) (hi : i ≠ x) : f.reads i + (if i ∈ E then 1 else 0) ≤ 1 := by
    simpa [hi] using hreads i
  have hall (i : Fin 5) : f.reads i + (if i ∈ E then 1 else 0) ≤ 2 :=
    (hreads i).trans (by split <;> omega)
  have hex : ∃ s : Fin 5, s ≠ x ∧ 0 < f.reads s := by
    by_contra hn
    push Not at hn
    apply hnt
    let G (b : Bool) := f.eval (fun i => if i = x then b else false)
    have he : (fun z => f.eval z) = fun z => G (z x) := by
      funext z
      apply f.eval_eq_of_agree_reads
      intro i hi
      have hx : i = x := by
        by_contra hh
        have := hn i hh
        omega
      subst i
      simp
    rw [he]
    exact triv_comp G (triv_proj x)
  obtain ⟨s,hs,hspos⟩ := hex
  have hsone : f.reads s = 1 := by have := hsmall s hs; omega
  have hsE : s ∉ E := by
    intro he
    have hh := hsmall s hs
    simp [he,hsone] at hh
  have hzero (i : Fin 5) (hix : i ≠ x) (his : i ≠ s) : f.reads i = 0 := by
    by_contra hn
    have hh := hsmall i hix
    have hio : f.reads i = 1 := by omega
    have hiE : i ∉ E := by
      intro he
      simp [he,hio] at hh
    exact canonicalTwoPair_inside_cone_no_two_single_reads f E D hsupport hcompute hall
      his hiE hsE hio hsone
  refine ⟨s,hs,hsone,hsE,hzero,?_,?_⟩
  · refine ⟨fun a b => f.eval (fun i => if i = x then a else if i = s then b else false),?_⟩
    intro z
    apply f.eval_eq_of_agree_reads
    intro i hi
    by_cases hx : i = x
    · subst i
      simp
    · have he : i = s := by
        by_contra hne
        have := hzero i hx hne
        omega
      subst i
      simp [hx]
  · have hsum : (∑ i, f.reads i) = f.reads x + f.reads s := by
      calc
        (∑ i, f.reads i) =
            (∑ i : Fin 5, ((if i = x then f.reads x else 0) +
              (if i = s then f.reads s else 0))) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hx : i = x
          · subst i
            simp [hs.symm]
          by_cases he : i = s
          · subst i
            simp [hs]
          · simp [hx,he,hzero i hx he]
        _ = f.reads x + f.reads s := by simp [Finset.sum_add_distrib]
    have hcount := f.gateCount_add_one_eq_sum_reads
    have hx := hall x
    omega

end SortVsCheck
