module

public import SortVsCheck.AstraPairOutside
public import SortVsCheck.AstraPairXorCut

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Overwrite both probe coordinates of a background. -/
def pairProbeRow (p q : Fin 5) (z : Fin 5 → Bool) (a b : Bool) (i : Fin 5) : Bool :=
  if i = p then a else if i = q then b else z i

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

private theorem outside_witness_nonouter (p q : Fin 5) (hpq : p ≠ q)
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

/-- Either varying the remaining raw input alone witnesses AND and OR, or
there are AND, OR, and zero-mixed backgrounds at one common XOR value. -/
theorem canonicalTwoPair_outside_rows
    {p q x s u : Fin 5} (hpq : p ≠ q)
    (_hpx : p ≠ x) (_hps : p ≠ s) (hpu : p ≠ u)
    (_hqx : q ≠ x) (_hqs : q ≠ s) (hqu : q ≠ u)
    (_hxs : x ≠ s) (hxu : x ≠ u) (hsu : s ≠ u) :
    (∃ z : Fin 5 → Bool, ∀ a b c,
      canonicalTwoPair (pairProbeRow p q (upd u c z) a b) =
        if c then a || b else a && b) ∨
    ∃ (z : Bool → Fin 5 → Bool) (w : Fin 5 → Bool),
      (∀ a b c, canonicalTwoPair (pairProbeRow p q (z c) a b) =
        if c then a || b else a && b) ∧
      xor (z false x) (z false s) = xor (z true x) (z true s) ∧
      xor (w x) (w s) = xor (z false x) (z false s) ∧
      boolMixed (fun a b => canonicalTwoPair (pairProbeRow p q w a b)) = false := by
  by_cases ho : p.val < 2 ∧ q.val < 2
  · have hu : 2 ≤ u.val := by
      have hp := ho.1
      have hq := ho.2
      have hpu' : p.val ≠ u.val := fun e => hpu (Fin.ext e)
      have hqu' : q.val ≠ u.val := fun e => hqu (Fin.ext e)
      have hpq' : p.val ≠ q.val := fun e => hpq (Fin.ext e)
      omega
    exact Or.inl (outside_witness_outer p q u hpq ho.1 ho.2 hu)
  obtain ⟨t,z,hpt,hqt,hw,hzero⟩ := outside_witness_nonouter p q hpq ho
  by_cases he : t = u
  · subst t
    exact Or.inl ⟨z,hw⟩
  right
  let base := upd t false z
  let rows (c : Bool) (i : Fin 5) := if c then !(base i) else base i
  refine ⟨rows,upd u (!(z u)) base,?_,?_,?_,hzero u hpu.symm hqu.symm (fun e => he e.symm)⟩
  · intro a b c
    cases c
    · exact hw a b false
    · have heval : pairProbeRow p q (rows true) a b =
          fun i => !(pairProbeRow p q base (!a) (!b) i) := by
        funext i
        by_cases hip : i = p
        · simp [pairProbeRow,hip]
        by_cases hiq : i = q
        · simp [pairProbeRow,hiq,hpq.symm]
        · simp [pairProbeRow,rows,hip,hiq]
      rw [heval,canonicalTwoPair_compl,show canonicalTwoPair
        (pairProbeRow p q base (!a) (!b)) = ((!a) && (!b)) from hw (!a) (!b) false]
      simp
  · change xor (base x) (base s) = xor (!(base x)) (!(base s))
    cases base x <;> cases base s <;> rfl
  · simp [rows,upd_ne hxu,upd_ne hsu]

end SortVsCheck
