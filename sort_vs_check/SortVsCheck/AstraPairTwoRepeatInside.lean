module

public import SortVsCheck.AstraPairTwoRepeatSplit
public import SortVsCheck.AstraPairOutsideRows

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

private theorem majority_cofactor (a b c : Bool) :
    majorityBit a b c = if c then a || b else a && b := by
  cases c
  · simp [majorityBit]
  · cases b <;> simp [majorityBit]

private theorem outside_witness_outer (p q u : Fin 5) (hpq : p ≠ q)
    (hp : p.val < 2) (hq : q.val < 2) (hu : 2 ≤ u.val) :
    ∃ z : Fin 5 → Bool, ∀ a b c,
      canonicalTwoPair (pairProbeRow p q (upd u c z) a b) =
        if c then a || b else a && b := by
  refine ⟨fun i => decide (i = (if u = 2 then 3 else 2)),?_⟩
  intro a b c
  rw [← majority_cofactor]
  fin_cases p <;> fin_cases q <;> fin_cases u <;>
    simp_all [canonicalTwoPair,pairProbeRow,majorityBit,upd,Function.update,
      Bool.and_comm,Bool.or_comm,Bool.or_left_comm]

theorem canonicalTwoPair_nonouter_witness (p q : Fin 5) (hpq : p ≠ q)
    (hn : ¬(p.val < 2 ∧ q.val < 2)) :
    ∃ (t : Fin 5) (z : Fin 5 → Bool), p ≠ t ∧ q ≠ t ∧
      (∀ a b c, canonicalTwoPair (pairProbeRow p q (upd t c z) a b) =
        if c then a || b else a && b) ∧
      ∀ u : Fin 5, u ≠ p → u ≠ q → u ≠ t →
        boolMixed (fun a b => canonicalTwoPair
          (pairProbeRow p q (upd u (!(z u)) (upd t false z)) a b)) = false := by
  let t : Fin 5 :=
    if p.val < 2 then (if p = 0 then 1 else 0)
    else if q.val < 2 then (if q = 0 then 1 else 0)
    else if p ≠ 2 ∧ q ≠ 2 then 2 else if p ≠ 3 ∧ q ≠ 3 then 3 else 4
  let z : Fin 5 → Bool := fun i =>
    if 2 ≤ p.val ∧ 2 ≤ q.val then decide (i = 0)
    else decide (i = (if p ≠ 2 ∧ q ≠ 2 ∧ t ≠ 2 then 2 else 3))
  refine ⟨t,z,?_,?_,?_,?_⟩
  · fin_cases p <;> fin_cases q <;> simp_all [t]
  · fin_cases p <;> fin_cases q <;> simp_all [t]
  · intro a b c
    rw [← majority_cofactor]
    fin_cases p <;> fin_cases q <;>
      simp_all [t,z,canonicalTwoPair,pairProbeRow,majorityBit,upd,Function.update,
        Bool.and_comm,Bool.or_comm,Bool.or_left_comm]
  · intro u hup huq hut
    fin_cases p <;> fin_cases q <;> fin_cases u <;>
      simp_all [t,z,canonicalTwoPair,pairProbeRow,boolMixed,majorityBit,upd,Function.update]

/-- Two outside probes and an unread third single input cannot occur
around a cut read at most twice. -/
theorem canonicalTwoPair_no_two_repeat_inside_single
    (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5)))
    (hcut : F.reads none ≤ 2)
    (hraw : ∀ i, H.reads i + F.reads (some i) ≤ 2)
    (hcompute : ∀ z : Fin 5 → Bool,
      F.eval (fun i => i.elim (H.eval z) z) = canonicalTwoPair z)
    {p q x s u : Fin 5} (hpq : p ≠ q)
    (hpx : p ≠ x) (hps : p ≠ s) (hpu : p ≠ u)
    (hqx : q ≠ x) (hqs : q ≠ s) (hqu : q ≠ u)
    (_hxs : x ≠ s) (hxu : x ≠ u) (hsu : s ≠ u)
    (hHp : H.reads p = 0) (hHq : H.reads q = 0)
    (hFp : F.reads (some p) = 1) (hFq : F.reads (some q) = 1)
    (hu : F.reads (some u) = 0) : False := by
  have noU (z : Fin 5 → Bool) (hw : ∀ a b c,
      canonicalTwoPair (pairProbeRow p q (upd u c z) a b) =
        if c then a || b else a && b) : False := by
    have hs' := canonicalTwoPair_toggler_splits H F hcut hraw hcompute hpq hpu hqu
      hHp hHq hFp hFq z (by
        intro a b c
        convert hw a b c using 1
        congr 1
        funext i
        simp [pairProbeRow,upd,Function.update_apply])
    omega
  by_cases ho : p.val < 2 ∧ q.val < 2
  · have hup' : 2 ≤ u.val := by
      have hp := ho.1
      have hq := ho.2
      have hpu' : p.val ≠ u.val := fun e => hpu (Fin.ext e)
      have hqu' : q.val ≠ u.val := fun e => hqu (Fin.ext e)
      have hpq' : p.val ≠ q.val := fun e => hpq (Fin.ext e)
      omega
    obtain ⟨z,hw⟩ := outside_witness_outer p q u hpq ho.1 ho.2 hup'
    exact noU z hw
  obtain ⟨t,z,hpt,hqt,hw,hzero⟩ := canonicalTwoPair_nonouter_witness p q hpq ho
  have htu : t ≠ u := by
    intro he
    subst t
    exact noU z hw
  let raw (c : Bool) := upd t c z
  let vm (r : Fin 5 → Bool) (i : Option (Fin 5)) :=
    i.elim (H.eval r) (fun j => if j = u then z u else r j)
  let rows (c : Bool) := vm (raw c)
  have hprobe (r : Fin 5 → Bool) (a b : Bool) :
      F.eval (fun i => if i = some p then a else if i = some q then b else vm r i) =
        canonicalTwoPair (pairProbeRow p q r a b) := by
    let w := pairProbeRow p q r a b
    have hH : H.eval r = H.eval w := by
      apply H.eval_eq_of_agree_reads
      intro i hi
      have hip : i ≠ p := by rintro rfl; omega
      have hiq : i ≠ q := by rintro rfl; omega
      simp [w,pairProbeRow,hip,hiq]
    rw [← hcompute w]
    apply F.eval_eq_of_agree_reads
    intro i hi
    cases i with
    | none => exact hH
    | some j =>
      have hju : j ≠ u := by rintro rfl; omega
      simp [vm,w,pairProbeRow,hju]
  have hw' (c a b : Bool) :
      F.eval (fun i => if i = some p then a else if i = some q then b else rows c i) =
        if c then a || b else a && b := (hprobe (raw c) a b).trans (hw a b c)
  let T := Finset.univ.filter (fun i : Option (Fin 5) =>
    i ≠ some p ∧ i ≠ some q ∧ rows false i ≠ rows true i)
  have hsub : T ⊆ ({none,some t} : Finset (Option (Fin 5))) := by
    intro i hi
    obtain ⟨_,_,hne⟩ := (Finset.mem_filter.mp hi).2
    cases i with
    | none => simp
    | some j =>
      have hj : j = t := by
        by_contra h
        exact hne (by simp [rows,vm,raw,upd_ne h])
      simp [hj]
  have hsplit := canonicalTwoPair_toggler_splits H F hcut hraw hcompute hpq hpt hqt
    hHp hHq hFp hFq z (by
      intro a b c
      convert hw a b c using 1
      congr 1
      funext i
      simp [pairProbeRow,upd,Function.update_apply])
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := F.reads)
    (fun _ _ _ => Nat.zero_le _)
  simp at hle
  have hbudget : (∑ i ∈ T, F.reads i) ≤ 3 := by omega
  have hdiff : rows false none ≠ rows true none := by
    intro he
    have hsub' : T ⊆ ({some t} : Finset (Option (Fin 5))) := by
      intro i hi
      rcases Finset.mem_insert.mp (hsub hi) with rfl | hh
      · exact ((Finset.mem_filter.mp hi).2.2.2 he).elim
      · exact hh
    have hsmall := Finset.sum_le_sum_of_subset_of_nonneg hsub' (f := F.reads)
      (fun _ _ _ => Nat.zero_le _)
    simp at hsmall
    have hlo := F.and_or_rows_changed_reads (p := some p) (q := some q)
      (by simpa using hpq) hFp hFq rows (fun _ b => b) hw'
    change 3 ≤ (∑ i ∈ T, F.reads i) + _ at hlo
    simp at hlo
    omega
  let bad := vm (upd u (!(z u)) (raw false))
  have hrawSame (j : Fin 5) : bad (some j) = rows false (some j) := by
    by_cases hj : j = u
    · simp [bad,rows,vm,hj]
    · simp [bad,rows,vm,hj,upd_ne hj]
  have hbad := F.and_or_rows_region_coverage (p := some p) (q := some q)
    (by simpa using hpq) hFp hFq rows hw' hbudget bad (by
      intro i hip hiq hid
      have hc : ∃ c, bad i = rows c i := by
        cases i with
        | some j => exact ⟨false,hrawSame j⟩
        | none =>
          by_cases he : bad none = rows false none
          · exact ⟨false,he⟩
          · refine ⟨true,?_⟩
            cases h₀ : rows false none <;> cases h₁ : rows true none <;>
              cases h₂ : bad none <;> simp_all
      obtain ⟨c,hc⟩ := hc
      refine ⟨c,hc,?_⟩
      intro j _ _ hj
      cases j with
      | none => exact (hdiff hj).elim
      | some j =>
        have hh := hrawSame j
        cases c
        · exact hh
        · exact hh.trans hj)
  have hz := hzero u hpu.symm hqu.symm htu.symm
  have he : boolMixed (fun a b => F.eval (fun i =>
      if i = some p then a else if i = some q then b else bad i)) =
      boolMixed (fun a b => canonicalTwoPair
        (pairProbeRow p q (upd u (!(z u)) (upd t false z)) a b)) := by
    unfold bad raw
    simp only [hprobe]
  rw [he,hz] at hbad
  contradiction

end SortVsCheck
