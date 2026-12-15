import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Bins
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log
import OAIMin.LinearAlgebra.MatrixExponent.Packing.RestoreCost
import OAIMin.LinearAlgebra.MatrixExponent.Packing.TetherHost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Extension
import OAIMin.LinearAlgebra.MatrixExponent.Shaving.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import Mathlib.Analysis.Real.Sqrt
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Projection

/-! # Weighted expansions with independent exterior positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {a b : ℕ}

/-- The index budget counts binary choices. Scalar factors include any
zero-arity stations removed between rounds. -/
def Expansion (f : Val x → Val y → F) (n : ℕ) (P : Board F x y a → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Board F x y a) (c : I → F),
    Fintype.card I ≤ 2 ^ n ∧ (∀ x y, ∑ i, c i * (q i).diagram.eval x y = f x y) ∧ ∀ i, P (q i)

variable {f : Val x → Val y → F}
variable {P P' : Board F x y a → Prop}
variable {Q : Board F x y b → Prop}
variable {n m : ℕ}

theorem Expansion.single (q : Board F x y a) (hq : P q) : Expansion q.diagram.eval n P :=
  ⟨Unit, inferInstance, fun _ => q, fun _ => 1, Nat.one_le_pow _ _ (by decide),
    fun _ _ => by simp, fun _ => hq⟩

theorem Expansion.mono (hf : Expansion f n P) (h : n ≤ m) (hp : ∀ q, P q → P' q) :
    Expansion f m P' := by
  obtain ⟨I, _, q, c, hi, he, hq⟩ := hf
  exact ⟨I, inferInstance, q, c, hi.trans (Nat.pow_le_pow_right (by decide) h), he, fun i => hp _ (hq i)⟩

theorem Expansion.bind (hf : Expansion f n P) (hg : ∀ q, P q → Expansion q.diagram.eval m Q) :
    Expansion f (n + m) Q := by
  obtain ⟨I, _, q, c, hi, he, hp⟩ := hf
  choose J hJ t d ht he' hp' using fun i => hg (q i) (hp i)
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun p => t p.1 p.2, fun p => c p.1 * d p.1 p.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma, pow_add]
    refine le_trans (sum_le_sum (s := univ) fun i _ => ht i) ?_
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (2 ^ m) hi
  · intro x y
    rw [Fintype.sum_sigma, ← he x y]
    apply sum_congr rfl
    intro i _
    rw [← he' i x y, mul_sum]
    exact sum_congr rfl (fun j _ => mul_assoc _ _ _)
  · exact fun p => hp' p.1 p.2

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Iterating rounds with uniform control of all summands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

/-- A round divides the total budget by `2^gain` and multiplies the
width by `2^growth`. The initial host degree bound is five. -/
structure Design (δ : ℝ) where
  D : ℕ
  steps : ℕ
  gain : ℕ
  growth : ℕ
  overhead : ℕ
  floor : ℝ
  large : 8 ≤ D
  steps_pos : 0 < steps
  gain_pos : 0 < gain
  growth_pos : 0 < growth
  overhead_large : 2 ≤ overhead
  floor_pos : 0 < floor
  floor_le : floor ≤ 4
  ratio : (growth : ℝ) ≤ gain * (1 + δ / 3)

namespace Design

variable {δ : ℝ}
variable (p : Design δ)

def width (T i : ℕ) := 2 ^ (p.growth * i) * T

def budget (L : ℝ) (i : ℕ) := L / (2 : ℝ) ^ (p.gain * i)

def bits (T : ℕ) (L : ℝ) := p.overhead * (1 + Nat.clog 2 (T + 1)) * ⌈L / (T : ℝ)⌉₊

def Works (F : Type) [Field F] (T : ℕ) : Prop :=
  ∀ {x y : Wire} {h : ℕ} (P : Board F x y h) (r a : ℕ) (L : ℝ),
    P.Ready 5 p.D T L p.floor → a + p.steps * r ≤ h → p.overhead ≤ 2 ^ r →
    ((wd x + wd y : ℕ) : ℝ) * p.D ≤ L → (p.overhead : ℝ) * T * P.seats ≤ L * (2 : ℝ) ^ r →
    Expansion P.diagram.eval (p.bits T L) (fun Q : Board F x y a =>
      Q.Ready 5 p.D (2 ^ p.growth * T) (L / 2 ^ p.gain) p.floor ∧ Q.seats ≤ p.overhead * P.seats)

theorem width_succ (T i : ℕ) : p.width T (i + 1) = 2 ^ p.growth * p.width T i := by
  simp only [width, mul_add, mul_one, pow_add]
  ring

theorem budget_succ (L : ℝ) (i : ℕ) : p.budget L (i + 1) = p.budget L i / 2 ^ p.gain := by
  simp only [budget, mul_add, mul_one, pow_add, div_div]

theorem iterate {F : Type} [Field F] {x y : Wire} {h : ℕ} (P : Board F x y h)
    (T j a r : ℕ) (L : ℝ) (initial : P.Ready 5 p.D T L p.floor)
    (steps : a + p.steps * j * r = h) (size : p.overhead ≤ 2 ^ r)
    (ok : ∀ i < j, p.Works F (p.width T i))
    (exposed : ∀ i < j, ((wd x + wd y : ℕ) : ℝ) * p.D ≤ p.budget L i)
    (slack : ∀ i < j, (p.overhead : ℝ) * p.width T i * (p.overhead ^ i * P.seats : ℕ) ≤
      p.budget L i * (2 : ℝ) ^ r) :
    Expansion P.diagram.eval (∑ i ∈ Finset.range j, p.bits (p.width T i) (p.budget L i))
      (fun Q : Board F x y a => Q.Ready 5 p.D (p.width T j) (p.budget L j) p.floor ∧
        Q.seats ≤ p.overhead ^ j * P.seats) := by
  induction j generalizing a with
  | zero =>
    have : a = h := by simpa using steps
    subst a
    refine Expansion.single P ?_
    simpa only [width, budget, pow_zero, mul_zero, div_one, one_mul, le_refl, and_true]
  | succ j ih =>
    have he := ih (a + p.steps * r) (by rw [← steps]; ring)
      (fun i hi => ok i (by omega)) (fun i hi => exposed i (by omega))
      (fun i hi => slack i (by omega))
    rw [Finset.sum_range_succ]
    apply he.bind
    rintro q ⟨hr, hb⟩
    have hm := ok j (by omega) q r a (p.budget L j) hr le_rfl size (exposed j (by omega))
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by positivity)).trans (slack j (by omega)))
    refine hm.mono le_rfl (fun t ht => ?_)
    rw [p.width_succ, p.budget_succ, pow_succ', mul_assoc]
    exact ⟨ht.1, ht.2.trans (Nat.mul_le_mul_left _ hb)⟩

end Design
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

section
/-!
# Restarting a round after tether restoration

The full degree may grow as a power whose exponent itself grows
exponentially in the number of beats. Only its logarithm enters the
mass loss. The square loss uses the shorter tree at a frozen member.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # From the initial stack to the terminal family of charged boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Design

open Finset
variable {δ : ℝ}
variable (p : Design δ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Design
end

/-!
# A uniform choice of stack and group sizes

The reserve exponent `M` affects the number of remaining blocks.
The exponent controlling the cost of one group is independent of `M`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

variable {δ : ℝ}
variable (p : Design δ)

namespace Levels

variable {p}
variable {M : ℕ}
variable (v : Levels p M)

end Levels

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Budgets at the exit of a round -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

namespace Plan
variable (s : Plan)

end Plan
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Splitting a concentrated term into core and frozen border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable {h D T R g u : ℕ}
variable (Q : LocalTerm F x y h u)
variable (hD : 2 ≤ D)
variable (hu : 0 < u)

namespace LocalTerm

end LocalTerm

namespace Concentrated
variable {Q hD hu}
variable {C d : ℕ}
variable {W : ℝ}
variable {P : Input F x y h D T R g W}
variable (hq : Concentrated P Q C d 10)
include hq

end Concentrated
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Turning a reduced core back into a charged board -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a u z D : ℕ}
variable (Q : LocalTerm F x y h u)

variable {Q}
variable {s : Plan}
variable (hs : s.Fits)
variable {L : ℝ}
variable {T R g : ℕ}
variable {P : Input F x y h s.D T R g (10000 * L)}
variable (hq : Concentrated P Q s.C s.d 10)
include hq

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Reducing one term of the local expansion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a r u z : ℕ}
variable {Q : LocalTerm F x y h u}
variable {s : Plan}
variable (hs : s.Fits)
variable (p : Reduction F s.c 3 s.b s.n s.e s.K s.ρ s.loss)
variable {L : ℝ}
variable {T R g : ℕ}
variable {P : Input F x y h s.D T R g (10000 * L)}
variable (hq : Concentrated P Q s.C s.d 10)
include hs
include p
include hq

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
