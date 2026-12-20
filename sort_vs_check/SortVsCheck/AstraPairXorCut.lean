module

public import SortVsCheck.AstraPairFlip
public import SortVsCheck.AstraPairFormulaLower

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

private theorem majorityBit_compl (a b c : Bool) :
    majorityBit (!a) (!b) (!c) = !(majorityBit a b c) := by
  cases a <;> cases b <;> simp [majorityBit]

theorem canonicalTwoPair_compl (z : Fin 5 → Bool) :
    canonicalTwoPair (fun i => !(z i)) = !(canonicalTwoPair z) := by
  simp only [canonicalTwoPair,majorityBit_compl]

/-- Cutting a signed XOR out of a derivation with only one remaining
read of every raw input cannot leave a formula for the canonical chain.
The cut output may have arbitrarily many reads. -/
theorem canonicalTwoPair_no_xor_cut_formula
    (f : PairFormula (Option (Fin 5))) {x s p q : Fin 5} (k : Bool)
    (hpx : p ≠ x) (hqx : q ≠ x) (hps : p ≠ s) (hqs : q ≠ s) (hpq : p ≠ q)
    (hp : f.reads (some p) = 1) (hq : f.reads (some q) = 1)
    (hs : f.reads (some s) = 0) (hr : ∀ i, f.reads (some i) ≤ 1)
    (hf : ∀ z : Fin 5 → Bool, f.eval (fun i =>
      i.elim (xor k (xor (z x) (z s))) z) = canonicalTwoPair z) : False := by
  obtain ⟨t,z,hpt,hqt,hw⟩ := canonicalTwoPair_majority_witness p q hpq
  let base (i : Fin 5) := if i = t then false else z i
  let raw (c : Bool) (i : Fin 5) := if c then !(base i) else base i
  let row (c a b : Bool) (i : Fin 5) := if i = p then a else if i = q then b else raw c i
  let v := xor k (xor (base x) (base s))
  let outer (c : Bool) (i : Option (Fin 5)) := i.elim v (raw c)
  have hrow (a b : Bool) : row true a b = fun i => !(row false (!a) (!b) i) := by
    funext i
    by_cases hip : i = p
    · simp [row,hip]
    by_cases hiq : i = q
    · simp [row,hiq,hpq.symm]
    simp [row,raw,hip,hiq]
  have hconst (c a b : Bool) : xor k (xor (row c a b x) (row c a b s)) = v := by
    have hx : row c a b x = raw c x := by simp [row,hpx.symm,hqx.symm]
    have hs' : row c a b s = raw c s := by simp [row,hps.symm,hqs.symm]
    rw [hx,hs']
    cases c
    · rfl
    · change xor k (xor (!(base x)) (!(base s))) = xor k (xor (base x) (base s))
      cases base x <;> cases base s <;> rfl
  have hcoe (c a b : Bool) :
      canonicalTwoPair (row c a b) = if c then a || b else a && b := by
    cases c
    · exact hw a b false
    · rw [hrow,canonicalTwoPair_compl]
      have he := hw (!a) (!b) false
      change canonicalTwoPair (row false (!a) (!b)) = _ at he
      rw [he]
      simp
  have hformula (c a b : Bool) :
      f.eval (fun i => if i = some p then a else if i = some q then b else outer c i) =
        if c then a || b else a && b := by
    have he : (fun i => if i = some p then a else if i = some q then b else outer c i) =
        fun i => i.elim (xor k (xor (row c a b x) (row c a b s))) (row c a b) := by
      funext i
      cases i <;> simp [outer,row,hconst]
    rw [he,hf,hcoe]
  have hflip := f.and_or_rows_changed_reads (p := some p) (q := some q)
    (by simpa using hpq) hp hq outer (fun _ b => b) hformula
  let T := Finset.univ.filter (fun i : Option (Fin 5) =>
    i ≠ some p ∧ i ≠ some q ∧ outer false i ≠ outer true i)
  change 3 ≤ (∑ i ∈ T, f.reads i) + _ at hflip
  simp at hflip
  let U := (((Finset.univ : Finset (Fin 5)).erase p).erase q).erase s
  have hcard : U.card = 2 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem,Finset.card_erase_of_mem,Finset.card_erase_of_mem]
    · decide
    · exact Finset.mem_univ _
    · simp [hpq.symm]
    · simp [hps.symm,hqs.symm]
  have hsub : T.erase (some s) ⊆ U.image some := by
    intro i hi
    obtain ⟨his,hiT⟩ := Finset.mem_erase.mp hi
    obtain ⟨hip,hiq,hchange⟩ := (Finset.mem_filter.mp hiT).2
    cases i with
    | none => exact (hchange rfl).elim
    | some j =>
      refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
      simp [U,show j ≠ s from fun he => his (congrArg some he),
        show j ≠ p from fun he => hip (congrArg some he),
        show j ≠ q from fun he => hiq (congrArg some he)]
  have hsum : (∑ i ∈ T, f.reads i) = ∑ i ∈ T.erase (some s), f.reads i := by
    by_cases hm : some s ∈ T
    · have he := Finset.sum_erase_add (s := T) (fun i => f.reads i) hm
      simpa [hs] using he.symm
    · rw [Finset.erase_eq_of_notMem hm]
  have hle : (∑ i ∈ T.erase (some s), f.reads i) ≤ (U.image some).card := by
    calc
      _ ≤ ∑ _i ∈ T.erase (some s), 1 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsub hi)
        exact hr j
      _ = (T.erase (some s)).card := by simp
      _ ≤ (U.image some).card := Finset.card_le_card hsub
  have hc : (U.image some).card = 2 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective (Fin 5)),hcard]
  omega

end SortVsCheck
