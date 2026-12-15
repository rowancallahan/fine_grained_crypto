import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Install.Products
import Mathlib.Data.Fintype.Option
import OAIMin.LinearAlgebra.MatrixExponent.Control.BucketNet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import OAIMin.LinearAlgebra.MatrixExponent.Radix.WideTag
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAIMin.LinearAlgebra.MatrixExponent.Control.Address
import Mathlib.Logic.Equiv.Fin.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Control.Named
import Mathlib.Data.Nat.Log

section
/-! # Packing whole fibres into bins of twice the average capacity -/

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Finset

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-! # Pushing a weighted network through deterministic postprocessing -/

namespace OAI.LinearAlgebra.MatrixExponent.Install

end OAI.LinearAlgebra.MatrixExponent.Install
end

/-! # Summing a weight over hidden indices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight
open Classical

variable {F I J : Type}
variable [Field F]
variable [Fintype I]
variable [Fintype J]

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section
/-! # Running a finite family of circuits on shared input bits -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

theorem finite_share {F I J C : Type} [Field F] [Fintype I] [Fintype J] [Fintype C]
    {m : ℕ} (f : C → (I → Bool) → J → Bool) (h : ∀ c, BNet F (f c) m) :
    BNet F (fun x (p : C × J) => f p.1 x p.2)
      (Fintype.card I + Fintype.card C * (5 * Fintype.card I + m)) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun T => ∀ f : T → (I → Bool) → J → Bool, (∀ c, BNet F (f c) m) →
      BNet F (fun x (p : T × J) => f p.1 x p.2)
        (Fintype.card I + Fintype.card T * (5 * Fintype.card I + m)))
    ?_ ?_ ?_ C f h
  · intro A B _ e ih g hg
    let := Fintype.ofEquiv B e.symm
    have h' := (ih (g ∘ e) (fun c => hg (e c))).rename (.refl I) (e.prodCongr (.refl J))
    rw [Fintype.card_congr e] at h'
    convert h' using 1
    funext x ⟨b, j⟩
    simp
  · intro g _
    have h' : Depends (fun x (p : PEmpty × J) => g p.1 x p.2) 0 := fun p => p.1.elim
    simpa using h'.bnet F
  · intro A _ ih g hg
    have h' := (hg none).pair (ih (fun a => g (some a)) (fun a => hg (some a)))
    convert h'.rename (.refl I) optionProdEquiv.symm using 1
    · funext x ⟨a, j⟩
      cases a <;> rfl
    · rw [Fintype.card_option]
      ring

end OAI.LinearAlgebra.MatrixExponent.Install.BNet
end

section
/-!
# Assigning endpoint records to batches

Compute a bucket mask for each batch and look up the mask bit at
each endpoint's source. The batch is active if the mask is nonempty.
The lookup works for repeated source identifiers.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {I J : Type}

variable (F : Type)
variable [Field F]
variable {w r : ℕ}
variable (ids : slots (word w) → Fin r)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Grouped transports before batching

The count and width of candidate groups may depend on the fixed
height ratio. The total width actually used must have a uniform bound.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

namespace Grid

variable (p : Grid)

end Grid

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Sizing the installation

The slack in each group is one batch. Choosing its exponent below the
group height absorbs the excess candidate capacity. Rounding the total
installed width to a power of two costs a factor at most two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-! # Converting bounded groups into candidate batches -/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F : Type}
variable [Field F]
variable {h v m n : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Cost of distributing the transports

The distribution cost can depend on the excess capacity `B`, which
is fixed before the height tends to infinity. The coefficient in the
bound on installed payload is independent of `B`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

end OAI.LinearAlgebra.MatrixExponent.Install
end
