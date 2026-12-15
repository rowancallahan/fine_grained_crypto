import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Bins
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Projection
import OAIMin.LinearAlgebra.MatrixExponent.Packing.FieldLift
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Suffix
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Pad
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Scale
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Beat
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Present
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Extension
import OAIMin.LinearAlgebra.MatrixExponent.Shaving.Defs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Packing the occurrences into sphere cells

First treat the group number as a host coordinate. Split it off again
after choosing simultaneous balanced partitions. The candidate host
is common to all groups, while the occupied cells can vary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable {h a g D T : ℕ}
variable {L θ : ℝ}
variable (P : Board F x y h)

structure Cells (a g D T : ℕ) (L : ℝ) where
  V : Type
  [fv : Fintype V]
  seats : Fintype.card V * 2 ^ a ≤ 2 * P.seats
  A : Type
  [fa : Fintype A]
  size : (Fintype.card A : ℝ) * D * T ≤ 17 * L
  site : A ↪ V × Cell a
  cell : P.diagram.V → A
  mass : ∀ c, push cell P.charge c ≤ (D : ℝ) * T
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := site (cell (P.diagram.source e))
    let p := site (cell (P.diagram.target e))
    p.2 = q.2 ∧ p.1 ∈ adj q.1

attribute [instance] Cells.fv Cells.fa

abbrev Board.groupLoad (a : ℕ) (ha : a ≤ h) (v : P.V × Cell a) (i : Cell (h - a)) :=
  push (splitAddr P.V a ha ∘ P.place) P.charge (v, i)

abbrev Board.Plan (a : ℕ) (ha : a ≤ h) (g D T : ℕ) :=
  Grouping (inGroup a P.adj) (inGroup a P.adj) g g 1 ((D : ℝ) * T / 2) (P.groupLoad a ha)

private theorem inGroup_sym (v z : P.V × Cell a) (hz : z ∈ inGroup a P.adj v) :
    v ∈ inGroup a P.adj z := by
  obtain ⟨he, hb⟩ := (mem_inGroup _ _ _ _).mp hz
  exact (mem_inGroup _ _ _ _).mpr ⟨P.sym _ _ he, hb.symm⟩

def Board.withCells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a))
    (G : P.Plan a ha.le g D T) : Cells P a ((4 * g) ^ 300) D T L := by
  let f := splitAddr P.V a ha.le ∘ P.place
  let w v i := push f P.charge (v, i)
  let N := inGroup a P.adj
  let B := (D : ℝ) * T / 2
  have hb : 0 < B := by unfold B; positivity
  let loc (p : (P.V × Cell a) × Cell (h - a)) := G.loc p.1 p.2
  let place : G.Colony ↪ Site P.V (h - a) × Cell a :=
    ⟨splitSite ∘ G.site, splitSite.injective.comp G.site_injective⟩
  have eq : (2 : ℝ) ^ 1 * B = (D : ℝ) * T := by unfold B; ring
  have count : (Fintype.card G.Colony : ℝ) * D * T ≤ 17 * L := by
    have total : (∑ v, ∑ i, w v i) ≤ L := by
      rw [← Fintype.sum_prod_type (push f P.charge), sum_push]
      exact ok.2.1
    have hs : (Fintype.card (P.V × Cell a) : ℝ) * ((D : ℝ) * T) ≤ L := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (h - a))
      refine le_trans ?_ slack
      simp only [Board.seats, Fintype.card_prod, card_cell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have he : (2 : ℝ) ^ a * 2 ^ (h - a) = 2 ^ h := by rw [← pow_add, Nat.add_sub_of_le ha.le]
      rw [← he]
      exact le_of_eq (by ring)
    have hm := G.card_bound
    change (Fintype.card G.Colony : ℝ) ≤ Fintype.card (P.V × Cell a) + 16 * (∑ v, ∑ i, w v i) / ((2 : ℝ) ^ 1 * B) at hm
    rw [eq] at hm
    have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ (D : ℝ) * T by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  refine {
    V := Site P.V (h - a)
    seats := ?_
    A := G.Colony
    size := count
    site := place
    cell := loc ∘ f
    mass := ?_
    adj := near P.adj g
    sym := near_symm P.sym g
    degree := near_card P.adj g hg ok.1
    edge := ?_ }
  · refine (Nat.mul_le_mul_right _ (Site.card P.V (h - a))).trans_eq ?_
    unfold Board.seats
    have he : (2 : ℕ) ^ (h - a) * 2 ^ a = 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel ha.le]
    rw [← he]
    ring
  · intro c
    rw [← push_comp]
    refine le_trans ?_ eq.le
    have hm := G.here_load hb.le (G.site c)
    simp only [Grouping.here, G.site_injective.eq_iff] at hm
    refine le_trans ?_ hm
    exact sum_le_sum (fun p _ => by unfold loc; split_ifs <;> rfl)
  · intro e
    let v := P.place (P.diagram.source e)
    let z := P.place (P.diagram.target e)
    obtain ⟨he, hz⟩ := P.edge e
    change z.2 = v.2 at he
    have h' : (z.1, ancestor ha.le z.2) ∈ N (v.1, ancestor ha.le v.2) :=
      (mem_inGroup _ _ _ _).mpr ⟨hz, congrArg (ancestor ha.le) he⟩
    have hd := G.here_full (inGroup_sym P) le_rfl h' (suffix a v.2)
    have hm := split_near P.adj g hd
    change (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).2 = _ ∧
      (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).1 ∈ _
    rw [congrArg (suffix a) he]
    exact ⟨hm.1.symm, hm.2⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Moving exterior bits to identity stations

Introduce one identity per exterior bit. Coarsening these by cell gives
one immobile station in each cell that has exterior ports.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Finset
open scoped Classical

variable {F V : Type}
variable [Field F]
variable {x y : Wire}

variable (G : Diagram F x y)

variable [Fintype V]
variable (o : G.V → V)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# The mobile and immobile stations in a cell

Use `D` slots for mobile stations and one for the exterior identity.
Discard the scalar slots only after retaining their product.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells

open Packing
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a g D T : ℕ}
variable {L : ℝ}
variable {P : Board F x y h}
variable (C : Cells P a g D T L)
variable (bin : P.diagram.V → Fin D)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

/-!
# Uniform width for the local input

A station can touch at most `D+1` slots in each of at most `g+1`
cells. Padding both orientations therefore adds at most `4T` to
its arity when `g < D` and `R D² ≤ T`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells

open Packing
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a g D T R : ℕ}
variable {L : ℝ}
variable {P : Board F x y h}
variable (C : Cells P a g D T L)
variable (bin : P.diagram.V → Fin D)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

/-! # The grouping step before local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Packing
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a g D T R : ℕ}
variable {L θ : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Adding the sphere grouping to the downstream round -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset

variable {F : Type}
variable [Field F]
variable {δ : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Terminal family of a stage

The weighted sum represents the whole tensor power exactly. This is
the expansion before the realization of its transcript as one network.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing
open Filter

variable {δ : ℝ}
variable {p : Design δ}
variable {M n T₀ : ℕ}
variable {a b ξ : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Terminal size estimates

Absorb powers of the logarithm of the height using arbitrary positive
slack. The exponent in the seat estimate does not depend on how many
blocks are reserved at the end.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Filter

variable {δ : ℝ}
variable {p : Design δ}
variable {M n T₀ : ℕ}
variable {a b ξ : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
