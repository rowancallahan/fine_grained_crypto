import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# Unique codes for expansion choices

Dependent sums concatenate stage codes. Products assign a separate
field to each independent local choice. Out-of-range indices are
rejected and padding gives no extra multiplicity.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

structure Selector (I C : Type) where
  write : I → C
  read : C → Option I
  valid : ∀ c i, read c = some i ↔ c = write i

namespace Selector

variable {I C D : Type}

theorem injective (S : Selector I C) : Function.Injective S.write := by
  intro i j he
  exact Option.some.inj (((S.valid _ i).mpr rfl).symm.trans ((S.valid _ j).mpr he))

def ordinal (n k : ℕ) (h : n ≤ k) : Selector (Fin n) (Fin k) where
  write := Fin.castLE h
  read c := if hc : c.val < n then some ⟨c.val, hc⟩ else none
  valid c i := by
    split
    · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_castLE]
    · rename_i hc
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      exact hc i.isLt

noncomputable section
open scoped Classical

theorem sum [Fintype C] [Fintype I] {F : Type} [AddCommMonoid F] (S : Selector I C)
    (f : I → F) : ∑ c, (S.read c).elim 0 f = ∑ i, f i := by
  have he (c : C) : (S.read c).elim 0 f = ∑ i, if c = S.write i then f i else 0 := by
    simp_rw [← S.valid]
    cases S.read c <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

end
end Selector
end OAI.LinearAlgebra.MatrixExponent.Transcript
