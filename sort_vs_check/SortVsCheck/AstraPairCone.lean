module

public import SortVsCheck.AstraPairFormula

@[expose] public section

namespace SortVsCheck.PairFormula
open scoped Classical

private def liftInputs {ι : Type*} : PairFormula ι → PairFormula (Option ι)
  | .leaf i => .leaf (some i)
  | .gate G l r => .gate G (liftInputs l) (liftInputs r)

private theorem eval_liftInputs {ι : Type*} (f : PairFormula ι) (z : Option ι → Bool) :
    (liftInputs f).eval z = f.eval (fun i => z (some i)) := by
  induction f <;> simp_all [liftInputs,eval]

private theorem reads_liftInputs {ι : Type*} [DecidableEq ι] (f : PairFormula ι) (i : ι) :
    (liftInputs f).reads (some i) = f.reads i := by
  induction f <;> simp_all [liftInputs,reads]

/-- A downstream unary map contributes at most one read of the toggler.
If it is the same on both witness rows, the formula itself needs all
three reads. -/
theorem majority_restriction_reads_with_context {ι : Type*} [DecidableEq ι]
    {p q t : ι} (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (f : PairFormula ι) (hp : f.reads p = 1) (hq : f.reads q = 1)
    (z : ι → Bool) (D : Bool → Bool → Bool)
    (h : ∀ a b c, D c (f.eval (fun i => if i = p then a else if i = q then b else
      if i = t then c else z i)) = if c then a || b else a && b) :
    3 ≤ f.reads t + (if D false = D true then 0 else 1) := by
  let j : Option ι := if D false = D true then none else some t
  let F : PairFormula (Option ι) := .gate (fun v c => D c v) (liftInputs f) (.leaf j)
  have hread (i : ι) :
      F.reads (some i) = f.reads i + (if some i = j then 1 else 0) := by
    simp [F,reads,reads_liftInputs]
  have hP : F.reads (some p) = 1 := by rw [hread,hp]; split <;> simp_all [j]
  have hQ : F.reads (some q) = 1 := by rw [hread,hq]; split <;> simp_all [j]
  have hR : F.reads (some t) = f.reads t + (if D false = D true then 0 else 1) := by
    rw [hread]
    by_cases he : D false = D true <;> simp [j,he]
  rw [← hR]
  apply F.majority_restriction_reads (p := some p) (q := some q)
    (by simpa using hpq) (by simpa using hpt) (by simpa using hqt) hP hQ
    (fun i => i.elim false z)
  intro a b c
  let row (i : Option ι) := if i = some p then a else if i = some q then b else
    if i = some t then c else i.elim false z
  change F.eval row = _
  have heval : (liftInputs f).eval row =
      f.eval (fun i => if i = p then a else if i = q then b else if i = t then c else z i) := by
    simp [eval_liftInputs,row]
  have hj (v : Bool) : D (row j) v = D c v := by
    by_cases he : D false = D true
    · simp only [j,ite_true,he,row,reduceCtorEq,Option.elim_none]
      cases c
      · rfl
      · exact congrFun he v
    · simp [j,he,row,hpt.symm,hqt.symm]
  change D (row j) ((liftInputs f).eval row) = _
  rw [hj,heval]
  exact h a b c

end SortVsCheck.PairFormula
