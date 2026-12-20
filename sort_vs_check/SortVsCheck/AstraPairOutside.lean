module

public import SortVsCheck.AstraPairRegionCoverage
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace SortVsCheck.PairFormula
open scoped Classical BigOperators

/-- In the outside-cone formula, inputs 0 and 1 are the probes, 2 is the
first cut, 3 is the second cut, and 4 is the remaining raw input. If the
first cut stays fixed between AND and OR witnesses, it already determines
that all other backgrounds with that same first-cut value have nonzero
mixed derivative on the probes. -/
theorem outside_cone_mixed_of_same_cut (f : PairFormula (Fin 5))
    (hp : f.reads 0 = 1) (hq : f.reads 1 = 1)
    (hJ : f.reads 3 ≤ 2) (hv : f.reads 4 ≤ 1)
    (z : Bool → Fin 5 → Bool)
    (hH : z false 2 = z true 2)
    (hw : ∀ c a b, f.eval (fun i => if i = 0 then a else if i = 1 then b else z c i) =
      if c then a || b else a && b)
    (w : Fin 5 → Bool) (hcut : w 2 = z false 2) :
    boolMixed (fun a b => f.eval (fun i => if i = 0 then a else if i = 1 then b else w i)) =
      true := by
  let T := Finset.univ.filter (fun i : Fin 5 => i ≠ 0 ∧ i ≠ 1 ∧ z false i ≠ z true i)
  have hm : (∑ i ∈ T, f.reads i) =
      (if z false 3 ≠ z true 3 then f.reads 3 else 0) +
        (if z false 4 ≠ z true 4 then f.reads 4 else 0) := by
    simp [T,Finset.sum_filter,Fin.sum_univ_succ,hH]
  have hbudget : (∑ i ∈ T, f.reads i) ≤ 3 := by
    rw [hm]
    split <;> split <;> omega
  have hlo := f.and_or_rows_changed_reads (p := 0) (q := 1) (by decide) hp hq z
      (fun _ b => b) hw
  change 3 ≤ (∑ i ∈ T, f.reads i) + _ at hlo
  simp only [ite_true,Nat.add_zero] at hlo
  rw [hm] at hlo
  have hJchange : z false 3 ≠ z true 3 := by
    intro he
    simp [he] at hlo
    split at hlo <;> omega
  have hvchange : z false 4 ≠ z true 4 := by
    intro he
    simp [he,hJchange] at hlo
    omega
  have agreeUnchanged (c : Bool) (j : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
      (he : z false j = z true j) : w j = z c j := by
    have hj2 : j = 2 := by
      fin_cases j <;> simp_all
    subst j
    cases c
    · exact hcut
    · exact hcut.trans hH
  apply f.and_or_rows_region_coverage (by decide : (0 : Fin 5) ≠ 1) hp hq z hw hbudget w
  intro i _ _ hi
  by_cases he : w i = z false i
  · exact ⟨false,he,agreeUnchanged false⟩
  · have he' : w i = z true i := by
      cases h₀ : z false i <;> cases h₁ : z true i <;> cases h₂ : w i <;> simp_all
    exact ⟨true,he',agreeUnchanged true⟩

/-- A zero-mixed background with the same first cut is impossible. -/
theorem outside_cone_no_zero_mixed (f : PairFormula (Fin 5))
    (hp : f.reads 0 = 1) (hq : f.reads 1 = 1)
    (hJ : f.reads 3 ≤ 2) (hv : f.reads 4 ≤ 1)
    (z : Bool → Fin 5 → Bool)
    (hH : z false 2 = z true 2)
    (hw : ∀ c a b, f.eval (fun i => if i = 0 then a else if i = 1 then b else z c i) =
      if c then a || b else a && b)
    (w : Fin 5 → Bool) (hcut : w 2 = z false 2)
    (hzero : boolMixed (fun a b => f.eval
      (fun i => if i = 0 then a else if i = 1 then b else w i)) = false) : False := by
  have htrue := outside_cone_mixed_of_same_cut f hp hq hJ hv z hH hw w hcut
  rw [hzero] at htrue
  contradiction

end SortVsCheck.PairFormula
