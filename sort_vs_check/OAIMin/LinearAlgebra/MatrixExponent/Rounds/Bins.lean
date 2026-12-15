import OAIMin.LinearAlgebra.MatrixExponent.Packing.Occupancy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Seats
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Pad
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Path

/-!
# Transposing a stack of parallel ports

At each layer one bit of the copy address is exchanged with the
corresponding bit of the port address. The remaining bits record the
order inside the bundle. This gives bounded degree without requiring
adjacent original stations to have comparable arities.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Classical

variable {V : Type}
variable {t : ℕ}
variable (d : V → ℕ)

abbrev Node := (Σ v, Cell (d v)) × Fin (t + 1)

namespace Node

variable {d}
variable (hd : ∀ v, d v ≤ t)

def address (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell (d v) :=
  fun i => if i.val < k then p i else x (i.castLE (hd v))

def atLayer (k : Fin (t + 1)) (x : Cell t) (p : Σ v, Cell (d v)) : Node (t := t) d :=
  (⟨p.1, address hd k.val p.1 x p.2⟩, k)

def start (v : V) (x : Cell t) : Node (t := t) d := (⟨v, ancestor (hd v) x⟩, 0)

@[simp] theorem layer_zero (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd 0 x p = start hd p.1 x := rfl

@[simp] theorem layer_last (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd (Fin.last t) x p = (p, Fin.last t) := by
  have he : address hd t p.1 x p.2 = p.2 := by
    funext i; exact ite_eq_left (i.isLt.trans_le (hd _))
  simp only [atLayer, Fin.val_last, he, Sigma.eta]

end Node
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Packing stations without losing the square budget

At each cell place the next station in any slot of load at most
the final average bound. This avoids a separate case for large stations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset
open scoped Classical

theorem bins {A B : Type} [Fintype A] [Fintype B] (f : A → B) (l : A → ℝ)
    (D : ℕ) (T : ℝ) (hD : 0 < D) (hl : ∀ x, 0 ≤ l x) (hb : ∀ b, push f l b ≤ D * T) :
    ∃ s : A → Fin D, (∑ z, (push (fun x => (f x, s x)) l z) ^ 2) ≤
      (∑ x, l x ^ 2) + 2 * T * (∑ x, l x) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let mass (S : Finset A) (s : A → Fin D) (z : B × Fin D) :=
    ∑ x ∈ S, if (f x, s x) = z then l x else 0
  have cap S s b : (∑ i, mass S s (b, i)) ≤ D * T := by
    unfold mass
    rw [sum_comm]
    simp only [Prod.mk.injEq, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero]
    refine le_trans ?_ (hb b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
      split_ifs <;> first | exact hl x | exact le_rfl
  have aux (S : Finset A) : ∃ s, (∑ z, (mass S s z) ^ 2) ≤
      (∑ x ∈ S, l x ^ 2) + 2 * T * (∑ x ∈ S, l x) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => ⟨0, hD⟩, by simp [mass]⟩
    | @insert x S hx ih =>
      obtain ⟨s, hs⟩ := ih
      have he : (∑ i, mass S s (f x, i)) ≤ ∑ _i : Fin D, T := by simpa using cap S s (f x)
      obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty he
      let s' := Function.update s x i
      have eq z : mass (insert x S) s' z = (if (f x, i) = z then l x else 0) + mass S s z := by
        unfold mass
        rw [sum_insert hx, show s' x = i by simp [s']]
        congr 1
        apply sum_congr rfl
        intro y hy
        rw [show s' y = s y from Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) _ _]
      have sq z : (mass (insert x S) s' z) ^ 2 ≤
          (if (f x, i) = z then l x ^ 2 + 2 * T * l x else 0) + (mass S s z) ^ 2 := by
        rw [eq]
        split_ifs with h
        · subst z
          nlinarith only [mul_le_mul_of_nonneg_right hi (hl x)]
        · simp
      refine ⟨s', ?_⟩
      have := sum_le_sum (s := univ) (fun z _ => sq z)
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at this
      rw [sum_insert hx, sum_insert hx]
      linarith
  obtain ⟨s, hs⟩ := aux univ
  refine ⟨s, ?_⟩
  have he z : push (fun x => (f x, s x)) l z = mass univ s z := by
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  simpa only [he] using hs

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# A bounded-degree host for an initial stack

The links along one station form a butterfly. On its last layer,
distinct original port addresses can each be joined to at most one
other address. This works also for parallel edges and loops.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing
open Classical

variable {F : Type}
variable {a b : Wire}
variable (G : Diagram F a b)
variable {h t : ℕ}

def other : G.End → G.End
  | .inl (.inr e) => .inr (.inr e)
  | .inr (.inr e) => .inl (.inr e)
  | x => x

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

/-! # Bounding port occupancy in a stack -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing
open Classical

variable {F : Type}
variable {a b : Wire}
variable (G : Diagram F a b)
variable {t h : ℕ}
end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

section
/-!
# The invariants at the boundary of each round

There is at most one station per occurrence. Empty hardware can carry
a scalar with zero charge. Positive charge covers the arity and has
a lower bound proportional to the current width.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset

structure Board (F : Type) (x y : Wire) (h : ℕ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  one : Function.Injective place
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ p.1 ∈ adj q.1
  charge : diagram.V → ℝ
  cover : ∀ v, diagram.arity v ≤ charge v

attribute [instance] Board.fv

namespace Board

variable {F : Type}
variable {x y : Wire}
variable {h : ℕ}
variable (P : Board F x y h)

def seats := Fintype.card P.V * 2 ^ h

def Ready (g D T : ℕ) (L θ : ℝ) : Prop :=
  (∀ v, (P.adj v).card ≤ g) ∧
  (∑ v, P.charge v) ≤ L ∧ (∑ v, P.charge v ^ 2) ≤ L * T ∧
  ∀ v, P.charge v ≤ (D : ℝ) * T / 2 ∧ (P.charge v = 0 ∨ θ * T ≤ P.charge v)

end Board
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# The initial bounded-degree stack

Each original wire is replaced by a path between the appropriate
addresses. Contracting its vertices layer by layer gives an exact
power, with all external bits of every copy exposed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing
open Classical

variable {F : Type}
variable [Field F]
variable {a b : Wire}
variable (G : Diagram F a b)
variable {t h n : ℕ}
end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end
