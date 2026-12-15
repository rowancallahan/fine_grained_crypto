import OAIMin.LinearAlgebra.MatrixExponent.Packing.RestoreCost
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Spans
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Bins
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Follow
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress

/-! # A single path through the full and short trees of a tether -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether.Plan
open Finset
open scoped Classical

variable {V G I : Type}
variable {r s w : ℕ}
variable {sw : Detour.Switch (End V r s) w}
variable (P : Plan sw G I)

abbrev length (w s : ℕ) := Detour.steps w + Nat.clog 2 s

def walk (i : I) (k : ℕ) :=
  if k < Detour.steps w then (P.group i, sw.path (P.ok i) k)
  else P.climb (k - Detour.steps w) i

theorem low (i : I) {k : ℕ} (h : k ≤ Detour.steps w) :
    P.walk i k = (P.group i, sw.path (P.ok i) k) := by
  unfold walk
  rcases h.eq_or_lt with rfl|hk
  · simp [climb]
  · exact ite_eq_left hk

theorem high (i : I) (k : ℕ) : P.walk i (Detour.steps w + k) = P.climb k i := by
  simp [walk]

@[simp] theorem walk_first (i : I) : P.walk i 0 = P.terminal i := by
  rw [low _ _ (Nat.zero_le _), Detour.Switch.path_zero]; rfl

@[simp] theorem walk_last (i : I) : P.walk i (length w s) = P.frozen i := by
  unfold length
  rw [high, climb, Tree.climb_top]; rfl

theorem walk_step (i : I) (k : Fin (length w s)) :
    (P.walk i k.val, P.walk i (k.val + 1)) =
      P.supply ((finSumFinEquiv.symm k).map (fun t => (t, i)) (fun t => (t, i))) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  rcases t with t|t
  · change (P.walk i t.val, P.walk i (t.val + 1)) = P.cold (t, i)
    rw [low _ _ t.isLt.le, low _ _ t.isLt]; rfl
  · change (P.walk i (Detour.steps w + t.val), P.walk i (Detour.steps w + t.val + 1)) = P.hot (t, i)
    rw [Nat.add_assoc, high, high]; rfl

theorem walk_simple (i : I) {k l : ℕ} (hk : k ≤ length w s) (hl : l ≤ length w s)
    (he : P.walk i k = P.walk i l) : k = l := by
  have cold {j q : ℕ} (hj : j ≤ Detour.steps w) (hq : q ≤ Detour.steps w)
      (h : P.walk i j = P.walk i q) : j = q := by
    rw [low _ _ hj, low _ _ hq] at h
    have e := (Prod.mk.inj h).2
    apply sw.path_inj _ hj hq _ e
    have ho := congrArg Detour.owner e
    rw [sw.path_owner, sw.path_owner] at ho
    cases a : Detour.Switch.side w j <;> cases b : Detour.Switch.side w q <;> simp_all
  have tip {j q : ℕ} (hj : j < Detour.steps w) (hq : Detour.steps w ≤ q)
      (h : P.walk i j = P.walk i q) : False := by
    have ho := congrArg (fun t => Detour.owner t.2) h
    simp only [walk, ite_eq_left hj, ite_eq_right hq.not_gt, climb, sw.path_owner] at ho
    cases e : Detour.Switch.side w j
    · simp [e, Detour.owner] at ho
    · have hu : P.walk i q = P.walk i (Detour.steps w) := by
        rw [walk, ite_eq_right hq.not_gt, low _ _ le_rfl, sw.path_last]
        unfold climb
        have ht : (Sum.inr (P.src i, Tree.tip (P.pin i)) : End V r s) =
            .inr (P.src i, Tree.climb (P.pin i) (q - Detour.steps w)) := by
          simpa [e, Detour.owner] using ho
        rw [ht]
      exact hj.ne (cold hj.le le_rfl (h.trans hu))
  by_cases a : k < Detour.steps w <;> by_cases b : l < Detour.steps w
  · exact cold a.le b.le he
  · exact (tip a (by omega) he).elim
  · exact (tip b (by omega) he.symm).elim
  · simp only [walk, ite_eq_right a, ite_eq_right b, climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at he
    unfold length at hk hl
    have eq := congrArg Fin.val (Tree.climb_injective (P.pin i)
      (a₁ := ⟨k - Detour.steps w, by omega⟩) (a₂ := ⟨l - Detour.steps w, by omega⟩) he)
    change k - Detour.steps w = l - Detour.steps w at eq
    omega

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether.Plan
end

/-!
# The directed layout of the restored network

Input tethers run from core to border and output tethers run in
reverse. This preserves direction at every surviving port.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore
open Finset
open scoped Classical

variable {F T : Type}
variable [Fintype T]
variable {a b x y : Wire}
variable {h u D r s : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L h u}
variable (A : G.Restore D r s)
variable (B : Border F T a b x y)
variable (he : L.tensor = B.tensor)

local notation "H" => B.attach G.diagram
local notation "n" => Tether.Plan.length (Tether.width D r s) s

private theorem length_pos : 0 < n := by unfold Tether.Plan.length Detour.steps; omega

def travel (i : slots x ⊕ slots y) (j : ℕ) :=
  A.plan.walk i (if i.isRight then n - j else j)

private theorem travel_start (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i 0 = A.owner ((H).source (.inr i)) := by
  cases i with
  | inl i => exact A.plan.walk_first _
  | inr j =>
    change A.plan.walk (.inr j) n = A.toFrozen (B.tensor (.inr j))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]

private theorem travel_last (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i n = A.owner ((H).target (.inr i)) := by
  cases i with
  | inl i =>
    change A.plan.walk (.inl i) n = A.toFrozen (B.tensor (.inl i))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]
  | inr j =>
    change A.plan.walk (.inr j) (n - n) = A.plan.terminal (.inr j)
    rw [Nat.sub_self, Tether.Plan.walk_first]

def route : Chain H (Cell h × A.Space) where
  owner := A.owner
  turns := Sum.elim (fun _ => 0) (fun _ => n - 1)
  node := Sum.elim (fun e i => if i = 0 then (A.oldCore e).1 else (A.oldCore e).2) A.travel
  start
    | .inl _ => rfl
    | .inr i => A.travel_start B i he
  finish
    | .inl _ => rfl
    | .inr i => by
      change A.travel i (n - 1 + 1) = _
      rw [Nat.sub_add_cancel length_pos]
      exact A.travel_last B i he

local notation "C" => A.route B he

private def index (i : slots x ⊕ slots y) : Fin (n - 1 + 1) ≃ Fin n :=
  (finCongr (Nat.sub_add_cancel length_pos)).trans (if i.isRight then Fin.revPerm else .refl _)

private def into : (C).Edge → A.Wires
  | ⟨.inl e, _⟩ => .inr e
  | ⟨.inr i, j⟩ =>
    .inl ((finSumFinEquiv.symm (index i j)).map (fun k => (k, i)) (fun k => (k, i)))

private def pick : A.Wires → (C).Edge
  | .inr e => ⟨.inl e, ⟨0, Nat.zero_lt_succ _⟩⟩
  | .inl (.inl (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inl j))⟩
  | .inl (.inr (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inr j))⟩

def arrows : (C).Edge ≃ A.Wires where
  toFun := A.into B he
  invFun := A.pick B he
  left_inv := by
    rintro ⟨e|i, j⟩
    · have hz : (j : Fin 1) = 0 := Fin.eq_zero j
      cases hz; rfl
    · obtain ⟨k, hk⟩ := ((index (D := D) (r := r) (s := s) i).symm).surjective j
      subst j
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      cases k <;> simp [pick, into]
  right_inv := by rintro ((⟨k, i⟩|⟨k, i⟩)|e) <;> simp [pick, into]

theorem links (e : (C).Edge) :
    ((C).src (.inr e), (C).dst (.inr e)) = A.supply (A.arrows B he e) ∨
    ((C).src (.inr e), (C).dst (.inr e)) = (A.supply (A.arrows B he e)).swap := by
  rcases e with ⟨e|i, k⟩
  · have hz : (k : Fin 1) = 0 := Fin.eq_zero k
    cases hz; exact .inl rfl
  · let j : Fin n := index i k
    let g := A.plan.supply ((finSumFinEquiv.symm j).map (fun k => (k, i)) (fun k => (k, i)))
    have eq : g = (A.plan.walk i j.val, A.plan.walk i (j.val + 1)) := (A.plan.walk_step i j).symm
    change (A.travel i k.val, A.travel i (k.val + 1)) = g ∨
      (A.travel i k.val, A.travel i (k.val + 1)) = g.swap
    rw [eq]
    cases i with
    | inl i => exact .inl rfl
    | inr i =>
      right
      have hk : k.val < n - 1 + 1 := k.isLt
      have hp : 0 < n := length_pos
      have eqj : j.val = n - (k.val + 1) := rfl
      change (A.plan.walk _ (n - k.val), A.plan.walk _ (n - (k.val + 1))) =
        (A.plan.walk _ (j.val + 1), A.plan.walk _ j.val)
      rw [eqj, show n - (k.val + 1) + 1 = n - k.val by omega]

theorem simple (hc : ∀ e, (A.oldCore e).1 ≠ (A.oldCore e).2)
    {e : (H).E} {i j : ℕ} (hi : i ≤ (C).turns e + 1) (hj : j ≤ (C).turns e + 1)
    (hij : (C).node e i = (C).node e j) : i = j := by
  cases e with
  | inl e =>
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | exact (hc e hij).elim | exact (hc e hij.symm).elim
  | inr t =>
    change i ≤ n - 1 + 1 at hi
    change j ≤ n - 1 + 1 at hj
    rw [Nat.sub_add_cancel length_pos] at hi hj
    change A.travel t i = A.travel t j at hij
    unfold travel at hij
    split_ifs at hij
    · have := A.plan.walk_simple t (Nat.sub_le _ _) (Nat.sub_le _ _) hij
      omega
    · exact A.plan.walk_simple t hi hj hij

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-! # All charge estimates for the directed restoration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore
open Finset
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {a b x y : Wire}
variable {h u D r s : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L h u}
variable (A : G.Restore D r s)
variable (B : Border F T a b x y)
variable (he : L.tensor = B.tensor)
variable (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)

local notation "H" => B.attach G.diagram
local notation "C" => A.route B he

theorem route_support (e : (C).graph.E) :
    ((C).graph.target e).1 = ((C).graph.source e).1 ∧
      ((C).graph.target e).2 ∈ A.adj ((C).graph.source e).2 := by
  let P (z : (Cell h × A.Space) × (Cell h × A.Space)) :=
    z.2.1 = z.1.1 ∧ z.2.2 ∈ A.adj z.1.2
  change P ((C).src (.inr e), (C).dst (.inr e))
  have l := A.support (A.arrows B he e)
  rcases A.links B he e with hh|hh <;> rw [hh]
  · exact ⟨l.1.symm, l.2⟩
  · exact ⟨l.1, Tether.adj_symm _ _ G.cs _ _ l.2⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-! # Anchors of the core, contact trees and splitting trees -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore
open scoped Classical

variable {F T : Type}
variable [Fintype T]
variable {a b x y : Wire}
variable {h u D r s : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L h u}
variable (A : G.Restore D r s)
variable (B : Border F T a b x y)
variable (he : L.tensor = B.tensor)

local notation "H" => B.attach G.diagram
local notation "C" => A.route B he

def root (v : Cell h × A.Space) : Cell h × A.Space :=
  (v.1, (Detour.owner v.2).elim Tether.core (fun p => Tether.member p.1))

omit [Fintype T] in
theorem root_owner (v : G.diagram.V ⊕ T) : A.root (A.owner v) = A.owner v := by cases v <;> rfl

omit [Fintype T] in
theorem owner_inj (hp : Function.Injective G.units.place) : Function.Injective A.owner := by
  rintro (v|t) (w|z) e
  · exact congrArg Sum.inl (hp (A.core_injective e))
  · cases (congrArg Prod.snd e)
  · cases (congrArg Prod.snd e)
  · exact congrArg Sum.inr (A.frozen_injective e)

omit [Fintype T] in
theorem root_walk (i : slots x ⊕ slots y) (k : ℕ) :
    A.root (A.plan.walk i k) = A.plan.terminal i ∨ A.root (A.plan.walk i k) = A.plan.frozen i := by
  unfold Tether.Plan.walk
  split
  · unfold root
    simp only [Detour.Switch.path_owner]
    split <;> first | exact .inl rfl | exact .inr rfl
  · exact .inr rfl

omit [Fintype T] in
theorem travel_eq {i j : slots x ⊕ slots y} (hi : i.isRight = j.isRight)
    (hc : portEnd G.diagram i = portEnd G.diagram j) (ht : L.tensor i = L.tensor j) :
    A.travel i = A.travel j := by
  have hf : G.far i = G.far j := congrArg G.units.place hc
  have hp := (A.outlet i j ht).mpr hf
  funext k
  simp only [travel, hi, Tether.Plan.walk, Tether.Plan.climb, plan, ht, hf, hp]

theorem agree (e e' : (H).E) (hv : (H).source e = (H).source e')
    (hw : (H).target e = (H).target e') :
    (C).turns e = (C).turns e' ∧ (C).node e = (C).node e' := by
  rcases e with e|i|j <;> rcases e' with e'|i'|j' <;>
    first | exact (Sum.inl_ne_inr hv).elim | exact (Sum.inr_ne_inl hv).elim |
      exact (Sum.inl_ne_inr hw).elim | exact (Sum.inr_ne_inl hw).elim | skip
  · have es : G.diagram.source e = G.diagram.source e' := Sum.inl.inj hv
    have et : G.diagram.target e = G.diagram.target e' := Sum.inl.inj hw
    exact ⟨rfl, by simp [route, oldCore, es, et]⟩
  · refine ⟨rfl, A.travel_eq (i := .inl i) (j := .inl i') rfl (Sum.inl.inj hv) ?_⟩
    rw [he]; exact Sum.inr.inj hw
  · refine ⟨rfl, A.travel_eq (i := .inr j) (j := .inr j') rfl (Sum.inl.inj hw) ?_⟩
    rw [he]; exact Sum.inr.inj hv

def frame (hp : Function.Injective G.units.place) (hl : ∀ e, G.src e ≠ G.dst e) : (C).Frame where
  root := A.root
  one := A.owner_inj hp
  fix := A.root_owner
  agrees := A.agree B he
  simple := by
    intro e i j hi hj hij
    refine A.simple B he ?_ hi hj hij
    intro e he
    have hh := A.core_injective he
    rw [G.units.left, G.units.right] at hh
    exact hl _ (congrArg Prod.fst hh)
  atJoint := by
    rintro ⟨e|q, j⟩
    · exact Fin.elim0 j
    · let k := if q.isRight then Tether.Plan.length (Tether.width D r s) s - (j.val + 1) else j.val + 1
      have ht := A.root_walk q k
      rw [A.frozen_eq, he] at ht
      cases q
      · exact ht
      · exact ht.symm

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-!
# Local names for the tether switch

A location splits into its old host and a suffix of bounded size.
Number the switch pins using the channel leading to the remote host
and its suffix. No ordering of the long host addresses is involved.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Packing
open Coloring
open Finset
open History.Reset
open scoped Classical

def Template.Encodes.fullChart {F T : Type} [Field F] [Fintype T] {x y : Wire}
    {L : Fringe x y T} {u : ℕ} {D : Template F} {G : HostNet F L D.scheme.h u}
    {r : D.format.obj} (p : D.Encodes r G) (full : D.full = true) : Chart G.N D.scheme.d :=
  chart p.post.nav fun v w he => by
    have hm : w ∈ D.adj G v := by simpa [Template.adj, full] using he
    obtain ⟨i, hi, _⟩ := (p.edge v w).mp hm
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

namespace Restore
variable {V V' : Type}
variable {r s w d m D : ℕ}

def ends : Tether.End V r s ≃ V × Tether.End Unit r s where
  toFun
    | .inl v => (v, .inl ())
    | .inr ((v, i), p) => (v, .inr (((), i), p))
  invFun
    | (v, .inl _) => .inl v
    | (v, .inr ((_, i), p)) => .inr ((v, i), p)
  left_inv := by rintro (v|⟨⟨v, i⟩, p⟩) <;> rfl
  right_inv := by rintro ⟨v, _|⟨⟨_, i⟩, p⟩⟩ <;> rfl

def cells : Tether.Host V r s w ≃ V × Tether.Host Unit r s w where
  toFun
    | .inl x => ((ends x).1, .inl (ends x).2)
    | .inr (x, i) => ((ends x).1, .inr ((ends x).2, i))
  invFun
    | (v, .inl x) => .inl (ends.symm (v, x))
    | (v, .inr (x, i)) => .inr (ends.symm (v, x), i)
  left_inv := by rintro (x|⟨x, i⟩) <;> simp
  right_inv := by rintro ⟨v, x|⟨x, i⟩⟩ <;> simp

def bits (r s w : ℕ) := Nat.clog 2 (Fintype.card (Tether.Host Unit r s w))

def suffix (r s w : ℕ) : Tether.Host Unit r s w ↪ B (bits r s w) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _))

def host (e : V ↪ B m) (r s w : ℕ) : Tether.Host V r s w ↪ B (m + bits r s w) :=
  cells.toEmbedding.trans ((e.prodMap (suffix r s w)).trans (Match.rowIndex _ _).symm.toEmbedding)

theorem near_iff (N : V → Finset V) (x y : Tether.End V r s) :
    y ∈ Tether.near N r s x ↔ (ends y).1 ∈ N (ends x).1 ∧ (ends y).2.isLeft ≠ (ends x).2.isLeft := by
  rcases x with v | ⟨⟨v, i⟩, k⟩ <;> rcases y with u | ⟨⟨u, j⟩, l⟩ <;> simp [Tether.near, ends]

variable {N : V → Finset V}
variable (H : Chart N d)

def pinKey (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Option (B d) × Tether.End Unit r s where
  toFun y := (H.label (ends x).1 (ends y.val).1, (ends y.val).2)
  inj' p q eq := by
    obtain ⟨hl, hp⟩ := Prod.mk.inj eq
    exact Subtype.ext (ends.injective (Prod.ext (H.inj _ (mem_insert_of_mem ((near_iff ..).mp p.property).1)
      (mem_insert_of_mem ((near_iff ..).mp q.property).1) hl) hp))

def pins (hd : ∀ v, (N v).card ≤ D) (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Fin (Tether.width D r s) :=
  rank (pinKey H x) (by simpa using Tether.near_card N D hd x)

variable {N' : V' → Finset V'}
variable (K : Chart N' d)
variable {x : Tether.End V r s}
variable {x' : Tether.End V' r s}

end Restore
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Transport of restored adjacency between matching neighborhoods -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing
open Coloring
open History.Reset
open Finset
open scoped Classical

variable {V V' : Type}
variable {r s d D : ℕ}
variable {N : V → Finset V}
local notation "W" => Tether.width D r s

def sw (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D) :
    Detour.Switch (Tether.End V r s) W :=
  ⟨Tether.near N r s, Tether.near_symm N hn, pins H hd⟩

variable [Fintype V]
variable (C : V → Finset V)
variable (q : Detour.Switch (Tether.End V r s) (Tether.width D r s))

private def branch : Tether.End V r s → Tether.End V r s → Prop
  | .inl v, .inl w => w ∈ C v
  | .inr (i, p), .inr (j, t) => i = j ∧ t ∈ Tree.adj p
  | _, _ => False

private def linked : Tether.Host V r s W → Tether.Host V r s W → Prop
  | .inl x, .inl y => branch C x y
  | .inl x, .inr (y, t) => x = y ∧ t = Tree.root W
  | .inr (x, p), .inl y => x = y ∧ p = Tree.root W
  | .inr (x, p), .inr (y, t) => (x = y ∧ t ∈ Tree.adj p) ∨ ∃ h : y ∈ q.near x,
      Tree.tip (q.pin x ⟨y, h⟩) = p ∧ Tree.tip (q.pin y ⟨x, q.sym _ _ h⟩) = t

private theorem linked_iff (x y : Tether.Host V r s W) :
    y ∈ Tether.adj q C x ↔ linked C q x y := by
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with x|⟨x, i⟩ <;> rcases y with y|⟨y, j⟩ <;>
      simp [Tether.adj, linked, branch]
    · change Sum.inl y ∈ (C x).image Sum.inl ↔ _
      simp
    · change Sum.inr (y, j) ∉ (C x).image Sum.inl
      simp
    · change Sum.inl y ∉ (Tree.adj i).image (fun k => Sum.inr (x, k))
      simp
    · change Sum.inr (y, j) ∈ (Tree.adj i).image (fun k => Sum.inr (x, k)) ↔ _
      simp [and_comm]
  · simp [Tether.adj, linked, eq_comm]
  · by_cases hp : p = Tree.root W <;> simp [Tether.adj, Detour.Switch.adj, hp, linked, eq_comm]
  · by_cases hp : p = Tree.root W <;> simp [Tether.adj, Detour.Switch.adj, hp, linked]
    all_goals
      refine or_congr (by tauto) ?_
      let : DecidableEq (Tether.End V r s) := Classical.typeDecidableEq _
      exact mem_filter_univ _

variable {C}
variable (H : Chart N d)
variable (hn : ∀ v u, u ∈ N v → v ∈ N u)
variable (hd : ∀ v, (N v).card ≤ D)

/-- All restored neighbors project to the previous closed one-neighborhood. -/
theorem project (hc : ∀ v, C v ⊆ N v) {x y : Tether.Host V r s W}
    (h : y ∈ Tether.adj (sw H hn hd) C x) :
    (cells y).1 ∈ insert (cells x).1 (N (cells x).1) := by
  rw [linked_iff] at h
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with v|⟨⟨v, i⟩, p⟩ <;> rcases y with u|⟨⟨u, j⟩, t⟩
    · exact mem_insert_of_mem (hc v h)
    · exact h.elim
    · exact h.elim
    · exact mem_insert.mpr (.inl (congrArg (fun z : V × Fin r => z.1) h.1.symm))
  · rw [h.1]; exact mem_insert_self _ _
  · rw [h.1]; exact mem_insert_self _ _
  · rcases h with ⟨rfl, _⟩|⟨hy, _⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((near_iff N x y).mp hy).1

variable [Fintype V']
variable {N' C' : V' → Finset V'}
variable (K : Chart N' d)
variable (hn' : ∀ v u, u ∈ N' v → v ∈ N' u)
variable (hd' : ∀ v, (N' v).card ≤ D)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # The base and short address of a moving tether -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing
open History.Reset

variable {V I U : Type}
variable {r s w : ℕ}
variable {q : Detour.Switch (Tether.End V r s) w}
variable (P : Tether.Plan q U I)

variable {F T F' T' : Type}
variable {a b a' b' : Wire}
variable {h u h' u' D d : ℕ}
variable {L : Fringe a b T}
variable {L' : Fringe a' b' T'}
variable {G : HostNet F L h u}
variable {G' : HostNet F' L' h' u'}
variable (A : G.Restore D r s)
variable (A' : G'.Restore D r s)
local notation "W" => Tether.width D r s

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Reading the full neighborhood from two-step walks

Equality of addresses is needed only once per host. The block
records see the resulting bits and the short edge masks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open History.Reset
open scoped Classical

abbrev radius (d : ℕ) := (d + 1) * 2
abbrev Equalities (d : ℕ) := Format.vec (radius d) (.vec (radius d) .bit)
abbrev Preview (d : ℕ) := Format.pair (Equalities d) (.vec (radius d) (Group.Flags d))

variable {F : Type}
variable {D : Template F}
local notation "d" => D.scheme.d

variable [Field F]
variable {T T' : Type}
variable [Fintype T]
variable [Fintype T']
variable {x y x' y' : Wire}
variable {u u' : ℕ}
variable {L : Fringe x y T}
variable {L' : Fringe x' y' T'}
variable {r r' : D.format.obj}
variable {G : HostNet F L D.scheme.h u}
variable {G' : HostNet F L' D.scheme.h u'}
variable (p : D.Encodes r G)
variable (p' : D.Encodes r' G')
variable (v : G.V)
variable (v' : G'.V)

variable {p p' v v'}
variable (h : Agree p p' v v')

variable (full : D.full = true)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end
