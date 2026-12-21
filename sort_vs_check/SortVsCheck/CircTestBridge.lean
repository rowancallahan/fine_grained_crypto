module

public import SortVsCheck.CircTest
public import Mathlib.Data.Nat.Bitwise

/-!
# Bridge step (a): the `Nat` truth tables are correct

`evalRow n gs r` evaluates the gate list on the single row `r` (as Booleans). For every row
`r < 2^n`, bit `r` of the table of node `v` (from `evalC`) is the value of node `v` on row `r`.
-/

@[expose] public section
namespace SortVsCheck.CircTest

def ttBit (tt : Nat) (a b : Bool) : Bool := (tt >>> (2 * a.toNat + b.toNat)) % 2 = 1

def evalRow (n : Nat) (gs : List (Nat × Nat × Nat)) (r : Nat) : Array Bool :=
  gs.foldl (fun acc g => acc.push (ttBit g.2.2 acc[g.1]! acc[g.2.1]!))
    ((List.range n).toArray.map fun i => (r >>> i) % 2 = 1)

theorem testBit_foldl_set (P : Nat → Prop) [DecidablePred P] (l : List Nat) (t x : Nat) :
    (l.foldl (fun t r => if P r then t ||| (1 <<< r) else t) t).testBit x =
      (t.testBit x || decide (x ∈ l ∧ P x)) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have h2 : (1 <<< a) = 2 ^ a := by rw [Nat.shiftLeft_eq, one_mul]
    by_cases hP : P a
    · simp only [hP, ite_true, Nat.testBit_or, h2, Nat.testBit_two_pow, List.mem_cons]
      by_cases hx : x = a
      · subst hx; simp [hP]
      · have hax : ¬ a = x := fun h => hx h.symm
        simp [hx, hax]
    · simp only [hP, ite_false, List.mem_cons]
      by_cases hx : x = a
      · subst hx; simp [hP]
      · simp [hx]

theorem inputTable_testBit (n i r : Nat) :
    (inputTable n i).testBit r = decide (r < 2 ^ n ∧ (r >>> i) % 2 = 1) := by
  unfold inputTable
  rw [testBit_foldl_set (fun r => (r >>> i) % 2 = 1)]
  simp [List.mem_range]

theorem full_testBit (n r : Nat) : (full n).testBit r = decide (r < 2 ^ n) := by
  unfold full
  exact Nat.testBit_two_pow_sub_one _ _

theorem gateTable_testBit {n r : Nat} (hr : r < 2 ^ n) (tt x y : Nat) :
    (gateTable n tt x y).testBit r = ttBit tt (x.testBit r) (y.testBit r) := by
  have hf : (full n).testBit r = true := by rw [full_testBit]; simpa using hr
  unfold gateTable ttBit
  cases hx : x.testBit r <;> cases hy : y.testBit r <;>
  by_cases h0 : tt % 2 = 1 <;> by_cases h1 : (tt >>> 1) % 2 = 1 <;>
  by_cases h2 : (tt >>> 2) % 2 = 1 <;> by_cases h3 : (tt >>> 3) % 2 = 1 <;>
  simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hf, hx, hy, h0, h1, h2, h3]

theorem push_nat (A : Array Nat) (x v : Nat) :
    (A.push x)[v]! = if v < A.size then A[v]! else if v = A.size then x else 0 := by
  simp only [getElem!_def, Array.getElem?_push]
  by_cases h : v = A.size
  · subst h; simp
  · simp [h]
    by_cases h2 : v < A.size
    · simp [h2]; intro h3; omega
    · simp [h2]

theorem push_bool (A : Array Bool) (x : Bool) (v : Nat) :
    (A.push x)[v]! = if v < A.size then A[v]! else if v = A.size then x else false := by
  simp only [getElem!_def, Array.getElem?_push]
  by_cases h : v = A.size
  · subst h; simp
  · simp [h]
    by_cases h2 : v < A.size
    · simp [h2]
    · simp [h2]

theorem fold_inv {n r : Nat} (hr : r < 2 ^ n) (gs : List (Nat × Nat × Nat)) :
    ∀ (A : Array Nat) (B : Array Bool), A.size = B.size → (∀ v : Nat, Nat.testBit A[v]! r = B[v]!) →
      let A' := gs.foldl (fun acc g => acc.push (gateTable n g.2.2 acc[g.1]! acc[g.2.1]!)) A
      let B' := gs.foldl (fun acc g => acc.push (ttBit g.2.2 acc[g.1]! acc[g.2.1]!)) B
      A'.size = B'.size ∧ ∀ v : Nat, Nat.testBit A'[v]! r = B'[v]! := by
  induction gs with
  | nil => intro A B hs h; exact ⟨hs, h⟩
  | cons g gs ih =>
    intro A B hs h
    simp only [List.foldl_cons]
    apply ih
    · simp [hs]
    · intro v
      rw [push_nat, push_bool, hs]
      split_ifs with h1 h2
      · exact h v
      · rw [gateTable_testBit hr, h, h]
      · simp

/-- **Bridge step (a).** Bit `r` of the table of node `v` is the value of node `v` on row `r`. -/
theorem evalC_testBit {n r : Nat} (hr : r < 2 ^ n) (gs : List (Nat × Nat × Nat)) (v : Nat) :
    Nat.testBit (evalC n gs)[v]! r = (evalRow n gs r)[v]! := by
  have h0 : ∀ v : Nat, Nat.testBit ((List.range n).toArray.map (inputTable n))[v]! r =
      ((List.range n).toArray.map fun i => decide ((r >>> i) % 2 = 1))[v]! := by
    intro v
    simp only [getElem!_def, Array.getElem?_map, List.getElem?_toArray]
    by_cases h : v < n <;> simp [h, inputTable_testBit, hr]
  exact (fold_inv hr gs _ _ (by simp) h0).2 v

end SortVsCheck.CircTest

#print axioms SortVsCheck.CircTest.evalC_testBit
