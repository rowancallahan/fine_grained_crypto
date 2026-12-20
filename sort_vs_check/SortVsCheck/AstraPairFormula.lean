module

public import SortVsCheck.AstraPairContexts

@[expose] public section

namespace SortVsCheck

/-- A binary Boolean formula with raw input leaves. -/
inductive PairFormula (ι : Type*) where
  | leaf (i : ι)
  | gate (op : Bool → Bool → Bool) (left right : PairFormula ι)

namespace PairFormula

def eval {ι : Type*} (z : ι → Bool) : PairFormula ι → Bool
  | .leaf i => z i
  | .gate op l r => op (eval z l) (eval z r)

def reads {ι : Type*} [DecidableEq ι] (i : ι) : PairFormula ι → Nat
  | .leaf j => if i = j then 1 else 0
  | .gate _ l r => reads i l + reads i r

/-- A formula with one distinguished hole. -/
inductive Context (ι : Type*) where
  | hole
  | left (op : Bool → Bool → Bool) (ctx : Context ι) (right : PairFormula ι)
  | right (op : Bool → Bool → Bool) (left : PairFormula ι) (ctx : Context ι)

namespace Context

def fill {ι : Type*} (f : PairFormula ι) : Context ι → PairFormula ι
  | .hole => f
  | .left op c r => .gate op (fill f c) r
  | .right op l c => .gate op l (fill f c)

def eval {ι : Type*} (z : ι → Bool) (v : Bool) : Context ι → Bool
  | .hole => v
  | .left op c r => op (eval z v c) (PairFormula.eval z r)
  | .right op l c => op (PairFormula.eval z l) (eval z v c)

def reads {ι : Type*} [DecidableEq ι] (i : ι) : Context ι → Nat
  | .hole => 0
  | .left _ c r => reads i c + PairFormula.reads i r
  | .right _ l c => PairFormula.reads i l + reads i c

theorem eval_fill {ι : Type*} (z : ι → Bool) (f : PairFormula ι) (c : Context ι) :
    PairFormula.eval z (c.fill f) = c.eval z (PairFormula.eval z f) := by
  induction c <;> simp_all [fill,eval,PairFormula.eval]

theorem reads_fill {ι : Type*} [DecidableEq ι] (i : ι) (f : PairFormula ι) (c : Context ι) :
    PairFormula.reads i (c.fill f) = c.reads i + PairFormula.reads i f := by
  induction c <;> simp_all [fill,reads,PairFormula.reads] <;> omega

end Context

theorem split_one {ι : Type*} [DecidableEq ι] (p : ι) (f : PairFormula ι)
    (h : f.reads p = 1) : ∃ c : Context ι, f = c.fill (.leaf p) := by
  induction f with
  | leaf q =>
    have he : p = q := by simpa [reads] using h
    subst q
    exact ⟨.hole,rfl⟩
  | gate op l r ihl ihr =>
    change l.reads p + r.reads p = 1 at h
    by_cases hl : l.reads p = 1
    · obtain ⟨c,hc⟩ := ihl hl
      exact ⟨.left op c r,by rw [hc]; rfl⟩
    · obtain ⟨c,hc⟩ := ihr (by omega)
      exact ⟨.right op l c,by rw [hc]; rfl⟩

/-- The unique paths from two single-read probes meet at a fixed binary
gate. The three contexts contain disjoint occurrences of every third input. -/
theorem split_two {ι : Type*} [DecidableEq ι] {p q : ι} (hpq : p ≠ q) (f : PairFormula ι)
    (hp : f.reads p = 1) (hq : f.reads q = 1) :
    ∃ (A B C : Context ι) (G : Bool → Bool → Bool) (a b : ι),
      ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∧
      f = C.fill (.gate G (A.fill (.leaf a)) (B.fill (.leaf b))) := by
  induction f with
  | leaf t =>
    have he : p = t := by simpa [reads] using hp
    have he' : q = t := by simpa [reads] using hq
    exact False.elim (hpq (he.trans he'.symm))
  | gate op l r ihl ihr =>
    change l.reads p + r.reads p = 1 at hp
    change l.reads q + r.reads q = 1 at hq
    by_cases hlp : l.reads p = 1 <;> by_cases hlq : l.reads q = 1
    · obtain ⟨A,B,C,G,a,b,hab,h⟩ := ihl hlp hlq
      exact ⟨A,B,.left op C r,G,a,b,hab,by rw [h]; rfl⟩
    · obtain ⟨A,ha⟩ := split_one p l hlp
      obtain ⟨B,hb⟩ := split_one q r (by omega)
      exact ⟨A,B,.hole,op,p,q,Or.inl ⟨rfl,rfl⟩,by rw [ha,hb]; rfl⟩
    · obtain ⟨A,ha⟩ := split_one p r (by omega)
      obtain ⟨B,hb⟩ := split_one q l hlq
      exact ⟨B,A,.hole,op,q,p,Or.inr ⟨rfl,rfl⟩,by rw [ha,hb]; rfl⟩
    · obtain ⟨A,B,C,G,a,b,hab,h⟩ := ihr (by omega) (by omega)
      exact ⟨A,B,.right op l C,G,a,b,hab,by rw [h]; rfl⟩

theorem eval_eq_of_agree_reads {ι : Type*} [DecidableEq ι] (f : PairFormula ι)
    {z w : ι → Bool} (h : ∀ i, 0 < f.reads i → z i = w i) :
    f.eval z = f.eval w := by
  induction f with
  | leaf i => exact h i (by simp [reads])
  | gate G l r ihl ihr =>
    simp only [eval]
    rw [ihl (fun i hi => h i (by simp only [reads]; omega)),
      ihr (fun i hi => h i (by simp only [reads]; omega))]

theorem Context.eval_eq_of_agree_reads {ι : Type*} [DecidableEq ι] (c : Context ι)
    {z w : ι → Bool} (h : ∀ i, 0 < c.reads i → z i = w i) (v : Bool) :
    c.eval z v = c.eval w v := by
  induction c with
  | hole => rfl
  | left G c r ih =>
    simp only [Context.eval]
    rw [ih (fun i hi => h i (by simp only [Context.reads]; omega)),
      r.eval_eq_of_agree_reads (fun i hi => h i (by simp only [Context.reads]; omega))]
  | right G l c ih =>
    simp only [Context.eval]
    rw [ih (fun i hi => h i (by simp only [Context.reads]; omega)),
      l.eval_eq_of_agree_reads (fun i hi => h i (by simp only [Context.reads]; omega))]

/-- If the two probes are single-read and a restriction to three inputs
realizes majority, the third input must be read at least three times. -/
theorem majority_restriction_reads {ι : Type*} [DecidableEq ι]
    {p q t : ι} (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (f : PairFormula ι) (hp : f.reads p = 1) (hq : f.reads q = 1) (z : ι → Bool)
    (h : ∀ a b c, f.eval (fun i => if i = p then a else if i = q then b else
      if i = t then c else z i) = if c then a || b else a && b) :
    3 ≤ f.reads t := by
  have ordered (a b : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
      (ha : f.reads a = 1) (hb : f.reads b = 1)
      (A B C : Context ι) (G : Bool → Bool → Bool)
      (hf : f = C.fill (.gate G (A.fill (.leaf a)) (B.fill (.leaf b))))
      (hfval : ∀ u v c, f.eval (fun i => if i = a then u else if i = b then v else
        if i = t then c else z i) = if c then u || v else u && v) : 3 ≤ f.reads t := by
    have hr (i : ι) : f.reads i = C.reads i + (A.reads i + (if i = a then 1 else 0) +
        (B.reads i + (if i = b then 1 else 0))) := by
      rw [hf,Context.reads_fill]
      simp only [reads,Context.reads_fill]
    have hza := hr a
    have hzb := hr b
    simp [hab] at hza
    simp [hab.symm] at hzb
    let base (c : Bool) (i : ι) := if i = t then c else z i
    let row (u v c : Bool) (i : ι) := if i = a then u else if i = b then v else base c i
    have ctxAgree (D : Context ι) (hDa : D.reads a = 0) (hDb : D.reads b = 0)
        (u v c w : Bool) : D.eval (row u v c) w = D.eval (base c) w := by
      apply D.eval_eq_of_agree_reads _ w
      intro i hi
      have hia : i ≠ a := by rintro rfl; omega
      have hib : i ≠ b := by rintro rfl; omega
      simp [row,hia,hib]
    have hwit (c u v : Bool) :
        C.eval (base c) (G (A.eval (base c) u) (B.eval (base c) v)) =
          if c then u || v else u && v := by
      have hval := hfval u v c
      change f.eval (row u v c) = _ at hval
      rw [hf,Context.eval_fill] at hval
      simp only [eval,Context.eval_fill,row,ite_eq_right hab.symm] at hval
      rw [ctxAgree A (by omega) (by omega),ctxAgree B (by omega) (by omega),
        ctxAgree C (by omega) (by omega)] at hval
      exact hval
    have hd := (majority_contexts_bijective_change G
      (fun c => A.eval (base c)) (fun c => B.eval (base c)) (fun c => C.eval (base c)) hwit).2
    have hpos (D : Context ι) (hd : D.eval (base false) ≠ D.eval (base true)) :
        0 < D.reads t := by
      by_contra hn
      apply hd
      funext v
      apply D.eval_eq_of_agree_reads _ v
      intro i hi
      have hne : i ≠ t := by rintro rfl; omega
      simp [base,hne]
    have ht := hr t
    have htA := hpos A hd.1
    have htB := hpos B hd.2.1
    have htC := hpos C hd.2.2
    omega
  obtain ⟨A,B,C,G,a,b,hab,hf⟩ := split_two hpq f hp hq
  rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · subst a
    subst b
    exact ordered p q hpq hpt hqt hp hq A B C G hf h
  · subst a
    subst b
    apply ordered q p hpq.symm hqt hpt hq hp A B C G hf
    intro u v c
    have he : (fun i => if i = q then u else if i = p then v else if i = t then c else z i) =
        (fun i => if i = p then v else if i = q then u else if i = t then c else z i) := by
      funext i
      by_cases hi : i = p
      · subst i; simp [hpq]
      · simp [hi]
    rw [he,h v u c,Bool.or_comm,Bool.and_comm]

end PairFormula
end SortVsCheck
