module

public import SortVsCheck.AstraPairXorCut

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- A second cone cannot contain two single-read probes when the first
cut is a signed XOR and remaining raw inputs retain their one-read budget. -/
theorem canonicalTwoPair_xor_cut_inside
    (f : PairFormula (Option (Fin 5))) {x s p q : Fin 5} (k : Bool)
    (hpx : p ≠ x) (hqx : q ≠ x) (hps : p ≠ s) (hqs : q ≠ s) (hpq : p ≠ q)
    (hp : f.reads (some p) = 1) (hq : f.reads (some q) = 1)
    (E : Finset (Fin 5)) (D : (Fin 5 → Bool) → Bool → Bool)
    (hpE : p ∉ E) (hqE : q ∉ E) (hsE : s ∉ E)
    (hs : f.reads (some s) = 0)
    (hr : ∀ i, f.reads (some i) + (if i ∈ E then 1 else 0) ≤ 1)
    (hD : ∀ z w, (∀ i ∈ E, z i = w i) →
      xor k (xor (z x) (z s)) = xor k (xor (w x) (w s)) → D z = D w)
    (hf : ∀ z : Fin 5 → Bool, D z (f.eval (fun i =>
      i.elim (xor k (xor (z x) (z s))) z)) = canonicalTwoPair z) : False := by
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
  let K (c : Bool) := D (raw c)
  have hK (c a b : Bool) : D (row c a b) = K c := by
    apply hD
    · intro i hi
      have hip : i ≠ p := fun e => hpE (e ▸ hi)
      have hiq : i ≠ q := fun e => hqE (e ▸ hi)
      simp [row,hip,hiq]
    · simp [row,hpx.symm,hqx.symm,hps.symm,hqs.symm]
  have hformula (c a b : Bool) :
      K c (f.eval (fun i => if i = some p then a else if i = some q then b else outer c i)) =
        if c then a || b else a && b := by
    have he : (fun i => if i = some p then a else if i = some q then b else outer c i) =
        fun i => i.elim (xor k (xor (row c a b x) (row c a b s))) (row c a b) := by
      funext i
      cases i <;> simp [outer,row,hconst]
    rw [he,← hK c a b,hf,hcoe]
  have hflip := f.and_or_rows_changed_reads (p := some p) (q := some q)
    (by simpa using hpq) hp hq outer K hformula
  let T := Finset.univ.filter (fun i : Option (Fin 5) =>
    i ≠ some p ∧ i ≠ some q ∧ outer false i ≠ outer true i)
  change 3 ≤ (∑ i ∈ T, f.reads i) + _ at hflip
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
  have hEsub : E ⊆ U := by
    intro i hi
    have hip : i ≠ p := fun e => hpE (e ▸ hi)
    have hiq : i ≠ q := fun e => hqE (e ▸ hi)
    have his : i ≠ s := fun e => hsE (e ▸ hi)
    simp [U,hip,hiq,his]
  have hKcost : (if K false = K true then 0 else 1) ≤
      ∑ i ∈ U, (if i ∈ E then 1 else 0) := by
    by_cases he : K false = K true
    · simp [he]
    · have hne : E.Nonempty := by
        by_contra hn
        apply he
        apply hD
        · intro i hi
          exact False.elim (hn ⟨i,hi⟩)
        · change xor k (xor (base x) (base s)) = xor k (xor (!(base x)) (!(base s)))
          cases base x <;> cases base s <;> rfl
      obtain ⟨i,hi⟩ := hne
      have hsingle := Finset.single_le_sum (f := fun j => if j ∈ E then 1 else 0)
        (fun _ _ => Nat.zero_le _) (hEsub hi)
      simpa [he,hi] using hsingle
  have hle : (∑ i ∈ T.erase (some s), f.reads i) ≤ ∑ i ∈ U, f.reads (some i) := by
    have hsub' := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => f.reads i) (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_image (fun _ _ _ _ he => Option.some_injective _ he)] at hsub'
  have hbudget : (∑ i ∈ U, f.reads (some i)) + (∑ i ∈ U, if i ∈ E then 1 else 0) ≤ 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ U, 1 := Finset.sum_le_sum (fun i _ => hr i)
      _ = 2 := by simp [hcard]
  omega

end SortVsCheck
