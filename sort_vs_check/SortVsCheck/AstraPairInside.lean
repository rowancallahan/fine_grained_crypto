module

public import SortVsCheck.AstraPairCone
public import SortVsCheck.AstraPairFormulaLower

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Two single-read probes cannot both lie exclusively inside a formula
cone when the cone and the external support together have at most two
reads per raw input. The downstream map may use the formula output
arbitrarily, but its other dependence must be supported on E. -/
theorem canonicalTwoPair_inside_cone_no_two_single_reads
    (f : PairFormula (Fin 5)) (E : Finset (Fin 5))
    (D : (Fin 5 → Bool) → Bool → Bool)
    (hsupport : ∀ z w, (∀ i ∈ E, z i = w i) → D z = D w)
    (hcompute : ∀ z, D z (f.eval z) = canonicalTwoPair z)
    (hreads : ∀ i, f.reads i + (if i ∈ E then 1 else 0) ≤ 2)
    {p q : Fin 5} (hpq : p ≠ q) (hpE : p ∉ E) (hqE : q ∉ E)
    (hp : f.reads p = 1) (hq : f.reads q = 1) : False := by
  obtain ⟨t,z,hpt,hqt,hwitness⟩ := canonicalTwoPair_majority_witness p q hpq
  let row (a b c : Bool) (i : Fin 5) :=
    if i = p then a else if i = q then b else if i = t then c else z i
  let K (c : Bool) := D (row false false c)
  have hK (a b c : Bool) : D (row a b c) = K c := by
    apply hsupport
    intro i hi
    have hip : i ≠ p := fun e => hpE (e ▸ hi)
    have hiq : i ≠ q := fun e => hqE (e ▸ hi)
    simp [row,hip,hiq]
  have hmajor (a b c : Bool) : K c (f.eval (row a b c)) =
      if c then a || b else a && b := by
    rw [← hK a b c,hcompute]
    exact hwitness a b c
  have hcost := f.majority_restriction_reads_with_context hpq hpt hqt hp hq z K hmajor
  have ht := hreads t
  by_cases htE : t ∈ E
  · simp only [htE,ite_true] at ht
    split at hcost <;> omega
  · have he : K false = K true := by
      apply hsupport
      intro i hi
      have hit : i ≠ t := fun e => htE (e ▸ hi)
      simp [row,hit]
    simp [he] at hcost
    simp [htE] at ht
    omega

end SortVsCheck
