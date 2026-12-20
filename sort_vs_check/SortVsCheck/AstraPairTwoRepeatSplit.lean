module

public import SortVsCheck.AstraPairFlip
public import SortVsCheck.AstraPairFormulaLower

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- A majority toggler for two single-read probes outside the shared cone
must be read once on each side of that cone. -/
theorem canonicalTwoPair_toggler_splits
    (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5)))
    (hcut : F.reads none ≤ 2)
    (hraw : ∀ i, H.reads i + F.reads (some i) ≤ 2)
    (hcompute : ∀ z : Fin 5 → Bool,
      F.eval (fun i => i.elim (H.eval z) z) = canonicalTwoPair z)
    {p q t : Fin 5} (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hHp : H.reads p = 0) (hHq : H.reads q = 0)
    (hFp : F.reads (some p) = 1) (hFq : F.reads (some q) = 1)
    (z : Fin 5 → Bool)
    (hw : ∀ a b c, canonicalTwoPair (fun i => if i = p then a else if i = q then b else
      if i = t then c else z i) = if c then a || b else a && b) :
    H.reads t = 1 ∧ F.reads (some t) = 1 := by
  let raw (c : Bool) (i : Fin 5) := if i = t then c else z i
  let rows (c : Bool) (i : Option (Fin 5)) := i.elim (H.eval (raw c)) (raw c)
  have hwit (c a b : Bool) :
      F.eval (fun i => if i = some p then a else if i = some q then b else rows c i) =
        if c then a || b else a && b := by
    let w (i : Fin 5) := if i = p then a else if i = q then b else raw c i
    have he : H.eval w = H.eval (raw c) := by
      apply H.eval_eq_of_agree_reads
      intro i hi
      have hip : i ≠ p := by rintro rfl; omega
      have hiq : i ≠ q := by rintro rfl; omega
      simp [w,hip,hiq]
    have hrow : (fun i => if i = some p then a else if i = some q then b else rows c i) =
        fun i => i.elim (H.eval w) w := by
      funext i
      cases i <;> simp [rows,w,he]
    rw [hrow,hcompute]
    exact hw a b c
  have hlo := F.and_or_rows_changed_reads (p := some p) (q := some q)
    (by simpa using hpq) hFp hFq rows (fun _ b => b) hwit
  simp only [ite_true,Nat.add_zero] at hlo
  let T := Finset.univ.filter (fun i : Option (Fin 5) =>
    i ≠ some p ∧ i ≠ some q ∧ rows false i ≠ rows true i)
  change 3 ≤ ∑ i ∈ T, F.reads i at hlo
  have hsub : T ⊆ ({none,some t} : Finset (Option (Fin 5))) := by
    intro i hi
    obtain ⟨_,_,hne⟩ := (Finset.mem_filter.mp hi).2
    cases i with
    | none => simp
    | some j =>
      have hj : j = t := by
        by_contra h
        exact hne (by simp [rows,raw,h])
      simp [hj]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := F.reads)
    (fun _ _ _ => Nat.zero_le _)
  simp at hle
  have htot := hraw t
  have hFpos : 1 ≤ F.reads (some t) := by omega
  have hHpos : 1 ≤ H.reads t := by
    by_contra hn
    have he : H.eval (raw false) = H.eval (raw true) := by
      apply H.eval_eq_of_agree_reads
      intro i hi
      have hit : i ≠ t := by rintro rfl; omega
      simp [raw,hit]
    have hsub' : T ⊆ ({some t} : Finset (Option (Fin 5))) := by
      intro i hi
      rcases Finset.mem_insert.mp (hsub hi) with rfl | h
      · have hc := (Finset.mem_filter.mp hi).2.2.2
        exact (hc he).elim
      · exact h
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub' (f := F.reads)
      (fun _ _ _ => Nat.zero_le _)
    simp at hh
    omega
  omega

end SortVsCheck
