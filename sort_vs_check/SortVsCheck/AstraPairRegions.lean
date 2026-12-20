module

public import SortVsCheck.AstraPairFlip

@[expose] public section

namespace SortVsCheck.PairFormula
open scoped Classical BigOperators

/-- If an AND-to-OR transition has a budget of at most three changed
reads, the three contexts at the probe LCA each consume exactly one. -/
theorem and_or_rows_exact_regions
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι} (hpq : p ≠ q)
    (f : PairFormula ι) (hp : f.reads p = 1) (hq : f.reads q = 1)
    (z : Bool → ι → Bool)
    (h : ∀ c a b, f.eval (fun i => if i = p then a else if i = q then b else z c i) =
      if c then a || b else a && b)
    (hbudget : (∑ i ∈ Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧
      z false i ≠ z true i), f.reads i) ≤ 3) :
    ∃ (A B C : Context ι) (G : Bool → Bool → Bool) (a b : ι),
      ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∧
      f = C.fill (.gate G (A.fill (.leaf a)) (B.fill (.leaf b))) ∧
      (∀ c u v, C.eval (z c) (G (A.eval (z c) u) (B.eval (z c) v)) =
        if c then u || v else u && v) ∧
      (∑ i ∈ Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧
        z false i ≠ z true i), A.reads i) = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧
        z false i ≠ z true i), B.reads i) = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧
        z false i ≠ z true i), C.reads i) = 1 := by
  let T := Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧ z false i ≠ z true i)
  obtain ⟨A,B,C,G,a,b,hab,hf⟩ := split_two hpq f hp hq
  have ha : f.reads a = 1 := by rcases hab with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hb : f.reads b = 1 := by rcases hab with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have hne : a ≠ b := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hpq
    · exact Ne.symm hpq
  have hT (i : ι) : i ∈ T ↔ i ≠ a ∧ i ≠ b ∧ z false i ≠ z true i := by
    rcases hab with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · simp [T,ha',hb']
    · simp [T,ha',hb',and_left_comm]
  let row (c u v : Bool) (i : ι) := if i = a then u else if i = b then v else z c i
  have hv (c u v : Bool) : f.eval (row c u v) = if c then u || v else u && v := by
    rcases hab with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · simpa [row,ha',hb'] using h c u v
    · have hr : row c u v = fun i => if i = p then v else if i = q then u else z c i := by
        funext i
        by_cases hi : i = p
        · subst i; simp [row,ha',hb',hpq]
        · simp [row,ha',hb',hi]
      rw [hr,h c v u,Bool.or_comm,Bool.and_comm]
  have hr (i : ι) : f.reads i = C.reads i + (A.reads i + (if i = a then 1 else 0) +
      (B.reads i + (if i = b then 1 else 0))) := by
    rw [hf,Context.reads_fill]
    simp only [reads,Context.reads_fill]
  have hza := hr a
  have hzb := hr b
  simp [hne] at hza
  simp [hne.symm] at hzb
  have ctxAgree (K : Context ι) (hKa : K.reads a = 0) (hKb : K.reads b = 0)
      (c u v w : Bool) : K.eval (row c u v) w = K.eval (z c) w := by
    apply K.eval_eq_of_agree_reads _ w
    intro i hi
    have hia : i ≠ a := by rintro rfl; omega
    have hib : i ≠ b := by rintro rfl; omega
    simp [row,hia,hib]
  have hwit (c u v : Bool) :
      C.eval (z c) (G (A.eval (z c) u) (B.eval (z c) v)) =
        if c then u || v else u && v := by
    have hval := hv c u v
    rw [hf,Context.eval_fill] at hval
    simp only [eval,Context.eval_fill,row,ite_eq_right hne.symm] at hval
    rw [ctxAgree A (by omega) (by omega),ctxAgree B (by omega) (by omega),
      ctxAgree C (by omega) (by omega)] at hval
    exact hval
  have hd := (majority_contexts_bijective_change G
    (fun c => A.eval (z c)) (fun c => B.eval (z c))
    (fun c => C.eval (z c)) hwit).2
  have changed (K : Context ι) (hKa : K.reads a = 0) (hKb : K.reads b = 0)
      (hd : K.eval (z false) ≠ K.eval (z true)) : 1 ≤ ∑ i ∈ T, K.reads i := by
    by_contra hn
    apply hd
    funext w
    apply K.eval_eq_of_agree_reads _ w
    intro i hi
    by_contra hdiff
    have hia : i ≠ a := by rintro rfl; omega
    have hib : i ≠ b := by rintro rfl; omega
    have hm := (hT i).mpr ⟨hia,hib,hdiff⟩
    have hle := Finset.single_le_sum (f := K.reads) (fun _ _ => Nat.zero_le _) hm
    omega
  have hA := changed A (by omega) (by omega) hd.1
  have hB := changed B (by omega) (by omega) hd.2.1
  have hC := changed C (by omega) (by omega) hd.2.2
  have hsum : (∑ i ∈ T, f.reads i) =
      (∑ i ∈ T, C.reads i) + (∑ i ∈ T, A.reads i) + (∑ i ∈ T, B.reads i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hia,hib,_⟩ := (hT i).mp hi
    simpa [hia,hib,Nat.add_assoc] using hr i
  change (∑ i ∈ T, f.reads i) ≤ 3 at hbudget
  refine ⟨A,B,C,G,a,b,hab,hf,hwit,?_,?_,?_⟩
  · change (∑ i ∈ T, A.reads i) = 1
    omega
  · change (∑ i ∈ T, B.reads i) = 1
    omega
  · change (∑ i ∈ T, C.reads i) = 1
    omega

end SortVsCheck.PairFormula
