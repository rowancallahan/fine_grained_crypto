module

public import SortVsCheck.AstraPairFormula
public import SortVsCheck.AstraTwoPair

@[expose] public section

namespace SortVsCheck

private theorem majorityBit_cofactor (a b c : Bool) :
    majorityBit a b c = if c then a || b else a && b := by
  cases c
  · simp [majorityBit]
  · cases b <;> simp [majorityBit]

/-- A probe pair extends to a majority witness triple. If both probes are
inner, keep the third inner bit and set the outer pair opposite. Otherwise
keep both outer bits and one inner bit, and set the other inners opposite. -/
theorem canonicalTwoPair_majority_witness (p q : Fin 5) (hpq : p ≠ q) :
    ∃ (t : Fin 5) (z : Fin 5 → Bool), p ≠ t ∧ q ≠ t ∧
      ∀ a b c, canonicalTwoPair (fun i => if i = p then a else if i = q then b else
        if i = t then c else z i) = if c then a || b else a && b := by
  let t : Fin 5 :=
    if p.val < 2 then (if q.val < 2 then 2 else if p = 0 then 1 else 0)
    else if q.val < 2 then (if q = 0 then 1 else 0)
    else if p ≠ 2 ∧ q ≠ 2 then 2 else if p ≠ 3 ∧ q ≠ 3 then 3 else 4
  let z : Fin 5 → Bool := fun i =>
    if 2 ≤ p.val ∧ 2 ≤ q.val then decide (i = 0)
    else decide (i = (if p ≠ 2 ∧ q ≠ 2 ∧ t ≠ 2 then 2 else 3))
  refine ⟨t,z,?_,?_,?_⟩
  · fin_cases p <;> fin_cases q <;> simp_all [t]
  · fin_cases p <;> fin_cases q <;> simp_all [t]
  · intro a b c
    rw [← majorityBit_cofactor]
    fin_cases p <;> fin_cases q <;>
      simp_all [t,z,canonicalTwoPair,majorityBit,Bool.and_comm,Bool.or_comm,
        Bool.or_left_comm]

/-- No formula realizing the canonical two-pair chain can simultaneously
have two single-read inputs and have at most two reads of every input. -/
theorem canonicalTwoPair_formula_not_two_single_reads (f : PairFormula (Fin 5))
    (hf : ∀ z, f.eval z = canonicalTwoPair z) (hreads : ∀ i, f.reads i ≤ 2)
    {p q : Fin 5} (hpq : p ≠ q) (hp : f.reads p = 1) (hq : f.reads q = 1) : False := by
  obtain ⟨t,z,hpt,hqt,h⟩ := canonicalTwoPair_majority_witness p q hpq
  have ht := f.majority_restriction_reads hpq hpt hqt hp hq z (by
    intro a b c
    rw [hf]
    exact h a b c)
  have := hreads t
  omega

end SortVsCheck
