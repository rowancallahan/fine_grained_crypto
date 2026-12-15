module

public import SortVsCheck.Basis.Gates

/-!
# Degeneration table for binary gates

Fixing one input of a binary gate to a constant leaves a unary Boolean function of the other
input, and there are only four: a constant, a copy, or a negation. `degenAt` computes which one
for any gate of arity 2 of any basis, and `degenAt_spec` is the restriction lemma: whenever the
fixed argument has the value `v`, the gate output equals that degenerate function of the other
argument. Concrete table entries for the gates of the bases of `Basis.Gates` are checked below.
-/

@[expose] public section

namespace SortVsCheck.GateBasis
open Cslib.Circuits SortVsCheck

/-- What a gate becomes when one input is fixed. -/
inductive Degen where
  | const (v : Bool)
  | copy
  | neg
  deriving DecidableEq

def Degen.eval : Degen → Bool → Bool
  | .const v, _ => v
  | .copy, q => q
  | .neg, q => !q

/-- Classify a unary function by its values at `false` and `true`. -/
def Degen.classify (g0 g1 : Bool) : Degen :=
  match g0, g1 with
  | false, false => .const false
  | true, true => .const true
  | false, true => .copy
  | true, false => .neg

theorem Degen.classify_eval (g : Bool → Bool) (q : Bool) :
    (Degen.classify (g false) (g true)).eval q = g q := by
  cases h0 : g false <;> cases h1 : g true <;> cases q <;> simp [Degen.classify, Degen.eval, h0, h1]

section
variable {σ : Signature.{0}} (I : Interpretation σ Bool)

/-- The other index of a binary gate. -/
def other (op : σ.Op) (h : σ.Arity op = 2) (i : Fin (σ.Arity op)) : Fin (σ.Arity op) :=
  ⟨1 - i.val, by omega⟩

/-- The gate `op` (arity 2) with input `i` fixed to `v`, as a function of the other input. -/
def fixed (op : σ.Op) (i : Fin (σ.Arity op)) (v q : Bool) : Bool :=
  I op (fun j => if j = i then v else q)

/-- The degeneration table entry of `op` at input `i` fixed to `v`. -/
def degenAt (op : σ.Op) (i : Fin (σ.Arity op)) (v : Bool) : Degen :=
  Degen.classify (fixed I op i v false) (fixed I op i v true)

/-- **Restriction lemma.** If input `i` of a binary gate carries `v`, the gate output is the
degenerate function `degenAt` of the other input. -/
theorem degenAt_spec (op : σ.Op) (h : σ.Arity op = 2) (i : Fin (σ.Arity op)) (v : Bool)
    (vals : Fin (σ.Arity op) → Bool) (hv : vals i = v) :
    I op vals = (degenAt I op i v).eval (vals (other op h i)) := by
  unfold degenAt
  rw [Degen.classify_eval (fixed I op i v)]
  unfold fixed
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp [hv]
  · have hne : other op h i ≠ i := by
      intro e
      have := congrArg Fin.val e
      have := i.isLt
      simp only [other] at *; omega
    have : j = other op h i := by
      apply Fin.ext
      have := j.isLt; have := i.isLt
      have : j.val ≠ i.val := fun e => hj (Fin.ext e)
      simp only [other]; omega
    simp [this, hne]

end

/-! ### Concrete table entries -/

/-- NAND: a fixed `false` forces `true`; a fixed `true` negates the other input. -/
example : degenAt nand.I () ⟨0, by decide⟩ false = .const true := by decide
example : degenAt nand.I () ⟨0, by decide⟩ true = .neg := by decide
example : degenAt nand.I () ⟨1, by decide⟩ true = .neg := by decide
/-- NOR: fixed `true` forces `false`; fixed `false` negates. -/
example : degenAt nor.I () ⟨0, by decide⟩ true = .const false := by decide
example : degenAt nor.I () ⟨0, by decide⟩ false = .neg := by decide
/-- XOR: fixed `false` copies; fixed `true` negates. -/
example : degenAt andXorNot.I XOp.xor ⟨0, by decide⟩ false = .copy := by decide
example : degenAt andXorNot.I XOp.xor ⟨1, by decide⟩ true = .neg := by decide
/-- AND: fixed `false` forces `false`; fixed `true` copies. OR dually. -/
example : degenAt andXorNot.I XOp.and ⟨0, by decide⟩ false = .const false := by decide
example : degenAt andXorNot.I XOp.and ⟨1, by decide⟩ true = .copy := by decide
example : degenAt deMorgan.I Boolean.Op.or ⟨0, by decide⟩ true = .const true := by decide
example : degenAt deMorgan.I Boolean.Op.or ⟨1, by decide⟩ false = .copy := by decide

end SortVsCheck.GateBasis
