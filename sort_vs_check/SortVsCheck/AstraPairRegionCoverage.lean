module

public import SortVsCheck.AstraPairRegions
public import SortVsCheck.AstraPairWitness

@[expose] public section

namespace SortVsCheck.PairFormula
open scoped Classical BigOperators

/-- Each region has just one changed read. If matching that coordinate
to a witness row also matches the unchanged nonprobe coordinates, the
three regions separately inherit witness bijections. -/
theorem and_or_rows_region_coverage
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι} (hpq : p ≠ q)
    (f : PairFormula ι) (hp : f.reads p = 1) (hq : f.reads q = 1)
    (z : Bool → ι → Bool)
    (h : ∀ c a b, f.eval (fun i => if i = p then a else if i = q then b else z c i) =
      if c then a || b else a && b)
    (hbudget : (∑ i ∈ Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧
      z false i ≠ z true i), f.reads i) ≤ 3)
    (w : ι → Bool)
    (hcover : ∀ i, i ≠ p → i ≠ q → z false i ≠ z true i →
      ∃ c, w i = z c i ∧
        ∀ j, j ≠ p → j ≠ q → z false j = z true j → w j = z c j) :
    boolMixed (fun a b => f.eval
      (fun i => if i = p then a else if i = q then b else w i)) = true := by
  let T := Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q ∧ z false i ≠ z true i)
  obtain ⟨A,B,C,G,a,b,hab,hf,hw,hA,hB,hC⟩ := f.and_or_rows_exact_regions hpq hp hq z h hbudget
  change (∑ i ∈ T, A.reads i) = 1 at hA
  change (∑ i ∈ T, B.reads i) = 1 at hB
  change (∑ i ∈ T, C.reads i) = 1 at hC
  have ha : f.reads a = 1 := by rcases hab with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hb : f.reads b = 1 := by rcases hab with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have hne : a ≠ b := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hpq
    · exact hpq.symm
  have hT (i : ι) : i ∈ T ↔ i ≠ a ∧ i ≠ b ∧ z false i ≠ z true i := by
    rcases hab with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · simp [T,ha',hb']
    · simp [T,ha',hb',and_left_comm]
  have hr (i : ι) : f.reads i = C.reads i + (A.reads i + (if i = a then 1 else 0) +
      (B.reads i + (if i = b then 1 else 0))) := by
    rw [hf,Context.reads_fill]
    simp only [reads,Context.reads_fill]
  have hra := hr a
  have hrb := hr b
  simp [hne] at hra
  simp [hne.symm] at hrb
  have matchContext (K : Context ι) (hKa : K.reads a = 0) (hKb : K.reads b = 0)
      (hK : (∑ i ∈ T, K.reads i) = 1) : ∃ c : Bool, K.eval w = K.eval (z c) := by
    have hex : ∃ i ∈ T, 0 < K.reads i := by
      by_contra hn
      push Not at hn
      have he : (∑ i ∈ T, K.reads i) = 0 :=
        Finset.sum_eq_zero (fun i hi => by have := hn i hi; omega)
      omega
    obtain ⟨i,hi,hipos⟩ := hex
    obtain ⟨hip,hiq,hid⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨c,hci,hc⟩ := hcover i hip hiq hid
    refine ⟨c,funext fun v => ?_⟩
    apply K.eval_eq_of_agree_reads _ v
    intro j hj
    have hja : j ≠ a := by rintro rfl; omega
    have hjb : j ≠ b := by rintro rfl; omega
    by_cases he : z false j = z true j
    · rcases hab with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
      · exact hc j (ha' ▸ hja) (hb' ▸ hjb) he
      · exact hc j (hb' ▸ hjb) (ha' ▸ hja) he
    have hji : j = i := by
      by_contra hn
      have hmem : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hn,(hT j).mpr ⟨hja,hjb,he⟩⟩
      have hle := Finset.single_le_sum (f := K.reads) (fun _ _ => Nat.zero_le _) hmem
      have hsum := Finset.sum_erase_add (s := T) K.reads hi
      omega
    exact hji ▸ hci
  let rows (r : Option Bool) := r.elim w z
  have hcov : boolMixed (fun u v => C.eval w (G (A.eval w u) (B.eval w v))) = true :=
    majority_contexts_arbitrary_coverage G (fun c => A.eval (rows c))
      (fun c => B.eval (rows c)) (fun c => C.eval (rows c)) some hw none
      (by obtain ⟨c,hc⟩ := matchContext A (by omega) (by omega) hA
          exact ⟨c,some c,hw c,hc⟩)
      (by obtain ⟨c,hc⟩ := matchContext B (by omega) (by omega) hB
          exact ⟨c,some c,hw c,hc⟩)
      (by obtain ⟨c,hc⟩ := matchContext C (by omega) (by omega) hC
          exact ⟨c,some c,hw c,hc⟩)
  have heval (u v : Bool) :
      f.eval (fun i => if i = a then u else if i = b then v else w i) =
        C.eval w (G (A.eval w u) (B.eval w v)) := by
    let row (i : ι) := if i = a then u else if i = b then v else w i
    have agree (K : Context ι) (hKa : K.reads a = 0) (hKb : K.reads b = 0) (d : Bool) :
        K.eval row d = K.eval w d := by
      apply K.eval_eq_of_agree_reads _ d
      intro i hi
      have hia : i ≠ a := by rintro rfl; omega
      have hib : i ≠ b := by rintro rfl; omega
      simp [row,hia,hib]
    change f.eval row = _
    rw [hf,Context.eval_fill]
    simp only [eval,Context.eval_fill,row,ite_eq_right hne.symm,ite_true]
    rw [agree A (by omega) (by omega),agree B (by omega) (by omega),
      agree C (by omega) (by omega)]
  have hm : boolMixed (fun u v => f.eval
      (fun i => if i = a then u else if i = b then v else w i)) = true := by
    simpa only [heval] using hcov
  rcases hab with ⟨rfl,rfl⟩ | ⟨ha',hb'⟩
  · exact hm
  · subst a
    subst b
    have hs (u v : Bool) :
        (fun i => if i = p then u else if i = q then v else w i) =
          (fun i => if i = q then v else if i = p then u else w i) := by
      funext i
      by_cases hi : i = p
      · subst i; simp [hpq]
      · simp [hi]
    simp only [boolMixed,hs]
    simpa only [boolMixed,Bool.xor_assoc,Bool.xor_left_comm] using hm

end SortVsCheck.PairFormula
