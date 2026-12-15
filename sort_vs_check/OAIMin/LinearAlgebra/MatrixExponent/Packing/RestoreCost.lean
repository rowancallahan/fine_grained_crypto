import OAIMin.LinearAlgebra.MatrixExponent.Packing.TetherHost
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Occupancy
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Path
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import Mathlib.Tactic.Linarith

/-!
# Routing exceptional units through their two contact trees

Descend to the tip assigned to the destination, cross its unique link,
then climb to the receiving terminal. The group label stays fixed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Detour

variable {w : ℕ}
variable {X : Type}
local notation "L" => Nat.clog 2 w

def steps (w : ℕ) := 2 * Nat.clog 2 w + 3

private def arm (x : X) (pin : Fin w) (k : ℕ) : Hub X w :=
  if k ≤ L then .inr (x, Tree.climb pin k) else .inl x

private theorem owner_arm (x : X) (pin : Fin w) (k : ℕ) : owner (arm x pin k) = x := by
  unfold arm
  split_ifs <;> rfl

private theorem arm_inj (x : X) (pin : Fin w) {i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1)
    (he : arm x pin i = arm x pin j) : i = j := by
  unfold arm at he
  split_ifs at he with h h'
  · have eq := (Prod.mk.inj (Sum.inr.inj he)).2
    exact congrArg Fin.val (Tree.climb_injective pin (a₁ := ⟨i, by omega⟩)
      (a₂ := ⟨j, by omega⟩) eq)
  · omega

namespace Switch
variable (sw : Switch X w)
variable {x y : X}

private theorem arm_adj [Fintype X] (x : X) (pin : Fin w) {i : ℕ} (hi : i ≤ L) :
    arm x pin (i + 1) ∈ sw.adj (arm x pin i) := by
  rcases hi.eq_or_lt with rfl | hi
  · apply sw.adj_symm
    simp [arm]
  · rw [arm, arm, ite_eq_left hi.le, ite_eq_left (by omega)]
    exact sw.adj_inner _ (Tree.climb_adj _ hi)

def path (hx : y ∈ sw.near x) (i : ℕ) : Hub X w :=
  if i ≤ L + 1 then arm x (sw.pin x ⟨y, hx⟩) (L + 1 - i)
  else arm y (sw.pin y ⟨x, sw.sym _ _ hx⟩) (i - (L + 2))

@[simp] theorem path_zero (hx : y ∈ sw.near x) : sw.path hx 0 = .inl x := by simp [path, arm]

@[simp] theorem path_last (hx : y ∈ sw.near x) : sw.path hx (steps w) = .inl y := by
  unfold path steps arm
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem path_adj [Fintype X] (hx : y ∈ sw.near x) {i : ℕ} (hi : i < steps w) :
    sw.path hx (i + 1) ∈ sw.adj (sw.path hx i) := by
  unfold steps at hi
  simp only [path]
  rcases lt_trichotomy i (L + 1) with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left (by omega), show L + 1 - i = L + 1 - (i + 1) + 1 by omega]
    exact sw.adj_symm _ _ (sw.arm_adj _ _ (by omega))
  · simpa [arm] using sw.adj_bridge x y hx
  · rw [ite_eq_right h.not_ge, ite_eq_right (by omega), show i + 1 - (L + 2) = i - (L + 2) + 1 by omega]
    exact sw.arm_adj _ _ (by omega)

/-- The endpoint owning an intermediate station. -/
def side (w i : ℕ) := decide (Nat.clog 2 w + 1 < i)

theorem path_owner (hx : y ∈ sw.near x) (i : ℕ) :
    owner (sw.path hx i) = if side w i then y else x := by
  by_cases h : i ≤ L + 1
  · simp [path, owner_arm, side, h, not_lt.mpr h]
  · simp [path, owner_arm, side, h, lt_of_not_ge h]

theorem path_inj (hx : y ∈ sw.near x) {i j : ℕ} (hi : i ≤ steps w) (hj : j ≤ steps w)
    (hs : side w i = side w j) (he : sw.path hx i = sw.path hx j) : i = j := by
  unfold steps at hi hj
  have iff : i ≤ L + 1 ↔ j ≤ L + 1 := by
    have : L + 1 < i ↔ L + 1 < j := by simpa [side] using hs
    omega
  unfold path at he
  by_cases h : i ≤ L + 1
  · rw [ite_eq_left h, ite_eq_left (iff.mp h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega
  · rw [ite_eq_right h, ite_eq_right (mt iff.mpr h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega

variable {U G : Type}
variable (group : U → G)
variable (ends : U → Bool → X)
variable (h : ∀ u, ends u true ∈ sw.near (ends u false))

def route (p : Fin (steps w) × U) : (G × Hub X w) × (G × Hub X w) :=
  ((group p.2, sw.path (h p.2) p.1.val), (group p.2, sw.path (h p.2) (p.1.val + 1)))

theorem route_adj [Fintype X] (p : Fin (steps w) × U) :
    (sw.route group ends h p).1.1 = (sw.route group ends h p).2.1 ∧
    (sw.route group ends h p).2.2 ∈ sw.adj (sw.route group ends h p).1.2 :=
  ⟨rfl, sw.path_adj (h p.2) p.1.isLt⟩

def rule [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet.Rule K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (Spectral.Packet.Rule.path K (fun i u => (group u, sw.path (h u) i)) (steps w)).congr
    (by simp only [path_zero, path_last]) rfl

open scoped Classical

/-- Each station on an arm is visited at most once. Count both wire
incidences at a visit, even when both ends have the same owner. -/
theorem route_degree [Fintype U] (z : G × Hub X w) :
    degree (sw.route group ends h) z ≤ 2 *
      degree (fun u => ((group u, ends u false), (group u, ends u true))) (z.1, owner z.2) := by
  let v := (z.1, owner z.2)
  let f (u : U) (s : Bool) := (group u, ends u s)
  let k := degree (fun u => (f u false, f u true)) v
  have each (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {p : Fin (steps w) × U //
        (group p.2, sw.path (h p.2) (p.1.val + n)) = z} ≤ k := by
    let S := {p : Fin (steps w) × U // (group p.2, sw.path (h p.2) (p.1.val + n)) = z}
    let T := {s : U × Bool // f s.1 s.2 = v}
    have hv (p : S) : f p.val.2 (side w (p.val.1.val + n)) = v := by
      unfold v
      refine Eq.trans ?_ (congrArg (fun a => (a.1, owner a.2)) p.property)
      simp only [path_owner]
      cases side w (p.val.1.val + n) <;> rfl
    let index (p : S) : T := ⟨(p.val.2, side w (p.val.1.val + n)), hv p⟩
    have hi : Function.Injective index := by
      rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, u'⟩, hu'⟩ e
      obtain ⟨he, hs⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change u = u' at he
      subst u'
      have t := congrArg Prod.snd (hu.trans hu'.symm)
      have ht : i.val + n = j.val + n := sw.path_inj (h u) (by omega) (by omega) hs t
      have : i = j := Fin.ext (by omega)
      subst j
      rfl
    have hk : Fintype.card T = k := by
      simp only [T, k, degree, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      exact add_comm _ _
    exact (Fintype.card_le_of_injective index hi).trans_eq hk
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (each 0 (by decide)) (each 1 (by decide)) using 1
  congr! 3

end Switch
end OAI.LinearAlgebra.MatrixExponent.Packing.Detour
end

/-!
# Routing tethers between frozen members and the core

A short splitting tree may carry the whole frozen charge. The long
addressing trees carry only the load of a single outlet or core endpoint.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open scoped Classical
open Finset

variable {V G I : Type}
variable {r s w : ℕ}
variable (sw : Detour.Switch (End V r s) w)

namespace Plan
variable {sw}
variable (P : Plan sw G I)

variable [Fintype V]

variable [Fintype I]
variable [Fintype G]

end Plan
end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

/-! # Squared arity on the short splitting trees -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V G I T : Type}
variable [Fintype I]

namespace Tether.Plan
variable {r s w : ℕ}
variable {sw : Detour.Switch (End V r s) w}
variable (P : Plan sw G I)
variable (f : I → T)
variable (sep : ∀ i j, P.group i = P.group j → P.src i = P.src j → f i = f j)

include sep

variable [Fintype V]
variable [Fintype G]
variable [Fintype T]

end Tether.Plan
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Indexing frozen members and tether outlets

A positive load floor and a bound on the total load at a site give a
bound on the required slots. One outlet per distinct core destination
suffices. Thus a group of parallel bits is never split.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open Finset
open scoped Classical

variable {I T V : Type}
variable [Fintype I]

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

/-! # Restoring individual frozen members on the common host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type}
variable {x y : Wire}
variable {h u : ℕ}
variable {L : Fringe x y T}
variable (G : HostNet F L h u)

def far (i : slots x ⊕ slots y) := G.units.place (portEnd G.diagram i)

namespace Restore
variable {G}
variable {D r s : ℕ}
variable (A : G.Restore D r s)
local notation "W" => Tether.width D r s

variable [Fintype T]

end Restore
end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Restoring the frozen border and the degree-four support

Keep the core wires and realize the tethers by one exact packet.
The orientation of each old incidence is retained. Exterior bits
are never identified, even when frozen members share a parking site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open scoped Classical
open Spectral

variable {F T : Type}
variable {a b x y : Wire}
variable {h u D r s : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L h u}
variable (A : G.Restore D r s)

variable [Fintype T]
variable [Field F]
variable (B : Border F T a b x y)
variable (hB : L.tensor = B.tensor)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-! # Total load and squared load after restoring bounded degree -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V W : Type}
variable [Fintype V]
variable {f : V → W}

namespace HostNet.Restore

variable {F T : Type}
variable [Fintype T]
variable {a b x y : Wire}
variable {h u D r s : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L h u}
variable (A : G.Restore D r s)

end HostNet.Restore
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Original tether multiplicities are lower bounds after cutting -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
open scoped Classical

variable {F : Type}
variable {a b : Wire}
variable {G : Diagram F a b}
variable (Z : Freeze G)

namespace Frame
variable {V : Type}
variable [Fintype V]
variable {h u : ℕ}
variable {Z}
variable (H : Z.Frame V h)
variable (hu : 0 < u)
variable (hd : Z.Divisible u)
variable (L : Fringe Z.x Z.y Z.Fixed)
variable (hL : L.tensor = Z.border.tensor)

end Frame
end OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
end
