module

public import SortVsCheck.AstraPairOutsideRows

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- In the second cut, precisely one of the two remaining raw inputs
enters the inner formula. The outer formula may reread the two cuts. -/
theorem canonicalTwoPair_outside_split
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
      F.eval (fun i => i.elim (J.eval w) w) = canonicalTwoPair z) :
    J.reads (some x) + J.reads (some u) = 1 := by
  have cover : ({p,q,x,s,u} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · decide
    all_goals simp [hpq,hpx,hps,hpu,hqx,hqs,hqu,hxs,hxu,hsu]
  have allRaw (i : Fin 5) : i = p ∨ i = q ∨ i = x ∨ i = s ∨ i = u := by
    have hi : i ∈ ({p,q,x,s,u} : Finset (Fin 5)) := by rw [cover]; exact Finset.mem_univ _
    simpa using hi
  have hJp : J.reads (some p) = 0 := by have := hraw p; omega
  have hJq : J.reads (some q) = 0 := by have := hraw q; omega
  obtain ⟨t,z,hpt,hqt,hw⟩ := canonicalTwoPair_majority_witness p q hpq
  let base (i : Fin 5) := if i = t then false else z i
  let raw (c : Bool) (i : Fin 5) := if c then !(base i) else base i
  let H := xor k (xor (base x) (base s))
  let mid (c : Bool) (i : Option (Fin 5)) := i.elim H (raw c)
  let rows (c : Bool) (i : Option (Option (Fin 5))) := i.elim (J.eval (mid c)) (mid c)
  have hxor (c : Bool) : xor k (xor (raw c x) (raw c s)) = H := by
    cases c
    · rfl
    · change xor k (xor (!(base x)) (!(base s))) = xor k (xor (base x) (base s))
      cases base x <;> cases base s <;> rfl
  have hwit (c a b : Bool) :
      F.eval (fun i => if i = some (some p) then a else if i = some (some q) then b
        else rows c i) = if c then a || b else a && b := by
    let r := pairProbeRow p q (raw c) a b
    have hx : xor k (xor (r x) (r s)) = H := by
      simpa [r,pairProbeRow,hpx.symm,hqx.symm,hps.symm,hqs.symm] using hxor c
    have hinner : J.eval (fun i => i.elim H r) = J.eval (mid c) := by
      apply J.eval_eq_of_agree_reads
      intro i hi
      cases i with
      | none => rfl
      | some j =>
        have hjp : j ≠ p := by rintro rfl; omega
        have hjq : j ≠ q := by rintro rfl; omega
        simp [r,mid,pairProbeRow,hjp,hjq]
    have heval :
        (fun i => if i = some (some p) then a else if i = some (some q) then b else rows c i) =
          fun i => i.elim (J.eval (fun j => j.elim H r)) (fun j => j.elim H r) := by
      funext i
      cases i with
      | none => simpa [rows] using hinner.symm
      | some j => cases j <;> simp [rows,mid,r,pairProbeRow]
    rw [heval,← hx]
    change _ = _
    rw [hcompute]
    cases c
    · exact hw a b false
    · have hc : r = fun i => !(pairProbeRow p q base (!a) (!b) i) := by
        funext i
        by_cases hip : i = p
        · simp [r,pairProbeRow,hip]
        by_cases hiq : i = q
        · simp [r,pairProbeRow,hiq,hpq.symm]
        · simp [r,pairProbeRow,raw,hip,hiq]
      rw [hc,canonicalTwoPair_compl]
      have hh := hw (!a) (!b) false
      change canonicalTwoPair (pairProbeRow p q base (!a) (!b)) = ((!a) && (!b)) at hh
      rw [hh]
      simp
  have hl := F.and_or_rows_changed_reads (p := some (some p)) (q := some (some q))
    (by simpa using hpq) hp hq rows (fun _ b => b) hwit
  simp only [ite_true,Nat.add_zero] at hl
  let g (i : Option (Option (Fin 5))) :=
    if i ≠ some (some p) ∧ i ≠ some (some q) ∧ rows false i ≠ rows true i
    then F.reads i else 0
  rw [Finset.sum_filter] at hl
  change 3 ≤ ∑ i, g i at hl
  have hsum : (∑ i, g i) = g none + g (some (some x)) + g (some (some u)) := by
    have he : (∑ i ∈ ({none,some (some x),some (some u)} : Finset (Option (Option (Fin 5)))), g i) =
        ∑ i, g i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      cases i with
      | none => exact (hi (by simp)).elim
      | some j =>
        cases j with
        | none => simp [g,rows,mid]
        | some i =>
          rcases allRaw i with rfl | rfl | rfl | rfl | rfl
          · simp [g]
          · simp [g]
          · exact (hi (by simp)).elim
          · have : F.reads (some (some i)) = 0 := by omega
            simp [g,this]
          · exact (hi (by simp)).elim
    rw [← he]
    simp [hxu,Nat.add_assoc]
  rw [hsum] at hl
  have gle (i) : g i ≤ F.reads i := by dsimp [g]; split <;> omega
  have hxle := hraw x
  have hule := hraw u
  have h0 := gle none
  have hx := gle (some (some x))
  have hu := gle (some (some u))
  by_cases hx0 : J.reads (some x) = 0
  · by_cases hu0 : J.reads (some u) = 0
    · have he : J.eval (mid false) = J.eval (mid true) := by
        apply J.eval_eq_of_agree_reads
        intro i hi
        cases i with
        | none => rfl
        | some i =>
          rcases allRaw i with rfl | rfl | rfl | rfl | rfl <;> omega
      have hg : g none = 0 := by simp [g,rows,he]
      omega
    · omega
  · by_cases hu0 : J.reads (some u) = 0
    · omega
    · omega

end SortVsCheck
