module

public import SortVsCheck.AstraPairOutsideRows

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- The two-cut formula configuration from the outside-cone argument
cannot compute the canonical two-pair chain. -/
theorem canonicalTwoPair_outside_two_cuts_impossible
    (f : PairFormula (Fin 5)) {p q x s u : Fin 5}
    (hpq : p ≠ q) (hpx : p ≠ x) (hps : p ≠ s) (hpu : p ≠ u)
    (hqx : q ≠ x) (hqs : q ≠ s) (hqu : q ≠ u)
    (hxs : x ≠ s) (hxu : x ≠ u) (hsu : s ≠ u)
    (hp : f.reads 0 = 1) (hq : f.reads 1 = 1)
    (hJ : f.reads 3 ≤ 2) (hv : f.reads 4 ≤ 1)
    (k choose : Bool) (J : Bool → Bool → Bool)
    (hf : ∀ z : Fin 5 → Bool,
      f.eval ![z p,z q,xor k (xor (z x) (z s)),
        J (xor k (xor (z x) (z s))) (if choose then z x else z u),
        if choose then z u else z x] = canonicalTwoPair z) : False := by
  let H (z : Fin 5 → Bool) := xor k (xor (z x) (z s))
  let enc (z : Fin 5 → Bool) : Fin 5 → Bool :=
    ![z p,z q,H z,J (H z) (if choose then z x else z u),if choose then z u else z x]
  have hprobe (z : Fin 5 → Bool) (a b : Bool) :
      f.eval (fun i => if i = 0 then a else if i = 1 then b else enc z i) =
        canonicalTwoPair (pairProbeRow p q z a b) := by
    have he : (fun i => if i = 0 then a else if i = 1 then b else enc z i) =
        enc (pairProbeRow p q z a b) := by
      funext i
      fin_cases i <;> simp [enc,H,pairProbeRow,hpq.symm,hpx.symm,hps.symm,hpu.symm,
        hqx.symm,hqs.symm,hqu.symm]
    rw [he]
    exact hf _
  rcases canonicalTwoPair_outside_rows hpq hpx hps hpu hqx hqs hqu hxs hxu hsu with
    ⟨z,hw⟩ | ⟨z,w,hw,hH,hcut,hzero⟩
  · let rows (c : Bool) := enc (upd u c z)
    have hw' (c a b : Bool) :
        f.eval (fun i => if i = 0 then a else if i = 1 then b else rows c i) =
          if c then a || b else a && b :=
      (hprobe (upd u c z) a b).trans (hw a b c)
    have hl := f.and_or_rows_changed_reads (p := 0) (q := 1) (by decide) hp hq
      rows (fun _ b => b) hw'
    simp only [ite_true,Nat.add_zero] at hl
    have hHfixed : rows false 2 = rows true 2 := by
      simp [rows,enc,H,upd_ne hxu,upd_ne hsu]
    have hsum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 5 =>
          i ≠ 0 ∧ i ≠ 1 ∧ rows false i ≠ rows true i), f.reads i) =
        (if rows false 3 ≠ rows true 3 then f.reads 3 else 0) +
          (if rows false 4 ≠ rows true 4 then f.reads 4 else 0) := by
      simp [Finset.sum_filter,Fin.sum_univ_succ,hHfixed]
    rw [hsum] at hl
    cases hsel : choose
    · have he : rows false 4 = rows true 4 := by
        simp [rows,enc,hsel,upd_ne hxu]
      simp [he] at hl
      split at hl <;> omega
    · have he : rows false 3 = rows true 3 := by
        simp [rows,enc,H,hsel,upd_ne hxu,upd_ne hsu]
      simp [he] at hl
      split at hl <;> omega
  · refine f.outside_cone_no_zero_mixed hp hq hJ hv (enc ∘ z) ?_ ?_ (enc w) ?_ ?_
    · change H (z false) = H (z true)
      simp [H,hH]
    · intro c a b
      exact (hprobe (z c) a b).trans (hw a b c)
    · change H w = H (z false)
      simp [H,hcut]
    · simpa only [hprobe] using hzero

end SortVsCheck
