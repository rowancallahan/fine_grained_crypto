module

public import SortVsCheck.AstraPairOutsideSplit
public import SortVsCheck.AstraPairOutsideFinish

@[expose] public section

namespace SortVsCheck
open scoped Classical

private def relabelFormula {ι κ : Type*} (ρ : ι → κ) : PairFormula ι → PairFormula κ
  | .leaf i => .leaf (ρ i)
  | .gate G l r => .gate G (relabelFormula ρ l) (relabelFormula ρ r)

private theorem relabelFormula_eval {ι κ : Type*} (ρ : ι → κ) (f : PairFormula ι)
    (z : κ → Bool) : (relabelFormula ρ f).eval z = f.eval (z ∘ ρ) := by
  induction f <;> simp_all [relabelFormula,PairFormula.eval,Function.comp_def]

private theorem relabelFormula_reads {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (ρ : ι → κ) (f : PairFormula ι) (i : ι) (j : κ)
    (hρ : ∀ a, ρ a = j ↔ a = i) : (relabelFormula ρ f).reads j = f.reads i := by
  induction f with
  | leaf a =>
    simp only [relabelFormula,PairFormula.reads,eq_comm (a := j),hρ,eq_comm (a := a)]
  | gate G l r hl hr =>
    simp only [relabelFormula,PairFormula.reads,hl,hr]

/-- The abstract inputs to the outside split already contradict the
canonical two-pair specification. -/
theorem canonicalTwoPair_outside_formula_impossible
    (J : PairFormula (Option (Fin 5))) (F : PairFormula (Option (Option (Fin 5))))
    {p q x s u : Fin 5} (hpq : p ≠ q)
    (hpx : p ≠ x) (hps : p ≠ s) (hpu : p ≠ u)
    (hqx : q ≠ x) (hqs : q ≠ s) (hqu : q ≠ u)
    (hxs : x ≠ s) (hxu : x ≠ u) (hsu : s ≠ u)
    (hp : F.reads (some (some p)) = 1) (hq : F.reads (some (some q)) = 1)
    (hJ : F.reads none ≤ 2)
    (hs : J.reads (some s) + F.reads (some (some s)) = 0)
    (hraw : ∀ i, J.reads (some i) + F.reads (some (some i)) ≤ 1)
    (k : Bool)
    (hcompute : ∀ z : Fin 5 → Bool,
      let H := xor k (xor (z x) (z s))
      let w : Option (Fin 5) → Bool := fun i => i.elim H z
      F.eval (fun i => i.elim (J.eval w) w) = canonicalTwoPair z) : False := by
  have hsplit := canonicalTwoPair_outside_split J F hpq hpx hps hpu hqx hqs hqu
    hxs hxu hsu hp hq hJ hs hraw k hcompute
  have cover : ({p,q,x,s,u} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · decide
    all_goals simp [hpq,hpx,hps,hpu,hqx,hqs,hqu,hxs,hxu,hsu]
  have allRaw (i : Fin 5) : i = p ∨ i = q ∨ i = x ∨ i = s ∨ i = u := by
    have hi : i ∈ ({p,q,x,s,u} : Finset (Fin 5)) := by rw [cover]; exact Finset.mem_univ _
    simpa using hi
  let H (z : Fin 5 → Bool) := xor k (xor (z x) (z s))
  have run (choose : Bool)
      (hin : J.reads (some (if choose then x else u)) = 1)
      (hout : J.reads (some (if choose then u else x)) = 0) : False := by
    let m := if choose then x else u
    let v := if choose then u else x
    have hpv : p ≠ v := by cases choose <;> first | exact hpx | exact hpu
    have hqv : q ≠ v := by cases choose <;> first | exact hqx | exact hqu
    have hJp : J.reads (some p) = 0 := by have := hraw p; omega
    have hJq : J.reads (some q) = 0 := by have := hraw q; omega
    have hJs : J.reads (some s) = 0 := by omega
    have hFs : F.reads (some (some s)) = 0 := by omega
    have hFm : F.reads (some (some m)) = 0 := by have := hraw m; change J.reads (some m) = 1 at hin; omega
    have allRaw' (i : Fin 5) : i = p ∨ i = q ∨ i = m ∨ i = s ∨ i = v := by
      have hh := allRaw i
      cases choose <;> simpa [m,v,or_comm,or_left_comm] using hh
    let B (h b : Bool) := J.eval (fun i => i.elim h (fun a => if a = m then b else false))
    have hB (z : Fin 5 → Bool) : J.eval (fun i => i.elim (H z) z) = B (H z) (z m) := by
      apply J.eval_eq_of_agree_reads
      intro i hi
      cases i with
      | none => rfl
      | some i =>
        have hm : i = m := by
          rcases allRaw' i with he | he | he | he | he
          · subst i; omega
          · subst i; omega
          · exact he
          · subst i; omega
          · subst i; change J.reads (some v) = 0 at hout; omega
        simp [hm]
    let ρ (j : Option (Option (Fin 5))) : Fin 5 :=
      match j with
      | none => 3
      | some none => 2
      | some (some i) => if i = p then 0 else if i = q then 1 else if i = v then 4 else 2
    have hρ0 (a) : ρ a = 0 ↔ a = some (some p) := by
      cases a with
      | none => simp [ρ]
      | some a =>
        cases a with
        | none => simp [ρ]
        | some i => by_cases h1 : i = p <;> by_cases h2 : i = q <;>
                    by_cases h3 : i = v <;> simp [ρ,h1,h2,h3,hpq.symm,hpv.symm,hqv.symm]
    have hρ1 (a) : ρ a = 1 ↔ a = some (some q) := by
      cases a with
      | none => simp [ρ]
      | some a =>
        cases a with
        | none => simp [ρ]
        | some i => by_cases h1 : i = p <;> by_cases h2 : i = q <;>
                    by_cases h3 : i = v <;> simp [ρ,h1,h2,h3,hpq,hpq.symm,hpv.symm,hqv.symm]
    have hρ3 (a) : ρ a = 3 ↔ a = none := by
      cases a with
      | none => simp [ρ]
      | some a =>
        cases a with
        | none => simp [ρ]
        | some i => by_cases h1 : i = p <;> by_cases h2 : i = q <;>
                    by_cases h3 : i = v <;> simp [ρ,h1,h2,h3,hpq.symm,hpv.symm,hqv.symm]
    have hρ4 (a) : ρ a = 4 ↔ a = some (some v) := by
      cases a with
      | none => simp [ρ]
      | some a =>
        cases a with
        | none => simp [ρ]
        | some i => by_cases h1 : i = p <;> by_cases h2 : i = q <;>
                    by_cases h3 : i = v <;> simp [ρ,h1,h2,h3,hpq.symm,hpv,hpv.symm,hqv,hqv.symm]
    let f := relabelFormula ρ F
    apply canonicalTwoPair_outside_two_cuts_impossible f hpq hpx hps hpu hqx hqs hqu
      hxs hxu hsu ((relabelFormula_reads ρ F _ _ hρ0).trans hp)
      ((relabelFormula_reads ρ F _ _ hρ1).trans hq)
      ((relabelFormula_reads ρ F _ _ hρ3).trans_le hJ)
      ((relabelFormula_reads ρ F _ _ hρ4).trans_le (by have := hraw v; omega)) k choose B
    intro z
    let Z : Fin 5 → Bool := ![z p,z q,H z,B (H z) (z m),z v]
    have hmz : (if choose then z x else z u) = z m := by cases choose <;> rfl
    have hvz : (if choose then z u else z x) = z v := by cases choose <;> rfl
    rw [hmz,hvz]
    change f.eval Z = canonicalTwoPair z
    rw [relabelFormula_eval]
    have he : F.eval (Z ∘ ρ) =
        F.eval (fun i => i.elim (J.eval (fun j => j.elim (H z) z)) (fun j => j.elim (H z) z)) := by
      apply F.eval_eq_of_agree_reads
      intro i hi
      cases i with
      | none => exact (hB z).symm
      | some a =>
        cases a with
        | none => rfl
        | some i =>
          rcases allRaw' i with he | he | he | he | he
          · subst i; simp [Z,ρ]
          · subst i; simp [Z,ρ,hpq.symm]
          · subst i; omega
          · subst i; omega
          · subst i; simp [Z,ρ,hpv.symm,hqv.symm]
    rw [he]
    exact hcompute z
  by_cases hx : J.reads (some x) = 1
  · exact run true hx (by change J.reads (some u) = 0; omega)
  · exact run false (by change J.reads (some u) = 1; omega) (by change J.reads (some x) = 0; omega)

end SortVsCheck
