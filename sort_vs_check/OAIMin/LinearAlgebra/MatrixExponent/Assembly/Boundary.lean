import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress

/-!
# Representing a diagram by short records

A local port bijection may change the order of the arguments of a
table. The table in the decoding menu reads the reordered arguments.
Only the normalized spans are required to align at both ends.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable (S : Scheme F)
variable (r : S.format.obj)
variable (G : Diagram F x y)

structure Seating where
  vertex : G.V ↪ S.Vtx
  pin : ∀ v, G.Port v ≃ S.LocalPin r (vertex v)
  cover : ∀ p : S.Pin r, ∃ v, vertex v = p.1.1
  sample : ∀ v t, S.table r (vertex v) t = Transcript.sample (G.table v) (t ∘ pin v)
  vacant : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

variable {S r G}

namespace Seating
variable (a : S.Seating r G)

def atPin (i : Σ v, G.Port v) := S.port r (a.vertex i.1) (a.pin i.1 i.2)

theorem atPin_bijective : Function.Bijective a.atPin := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have h' : v = w := a.vertex.injective (congrArg (fun p => p.1.1) h)
    subst w
    have hs : (a.pin v i).1 = (a.pin v j).1 := congrArg (fun p => p.1.2) h
    have hn : (a.pin v i).2.val = (a.pin v j).2.val := congrArg (fun p => p.2.val) h
    have ht : a.pin v i = a.pin v j :=
      Sigma.ext hs ((Fin.heq_ext_iff (congrArg (fun z => S.width r (a.vertex v, z)) hs)).mpr hn)
    rw [(a.pin v).injective ht]
  · rintro ⟨⟨v, j⟩, i⟩
    obtain ⟨u, hu⟩ := a.cover ⟨(v, j), i⟩
    change a.vertex u = v at hu
    subst v
    refine ⟨⟨u, (a.pin u).symm ⟨j, i⟩⟩, ?_⟩
    simp only [atPin, Equiv.apply_symm_apply]
    rfl

def ends : G.End ≃ S.Pin r := G.portEquiv.symm.trans (Equiv.ofBijective a.atPin a.atPin_bijective)

theorem ends_at (v : G.V) (p : G.Port v) :
    a.ends (G.portEquiv ⟨v, p⟩) = S.port r (a.vertex v) (a.pin v p) := by
  simp [ends, atPin]

end Seating

variable (S r G)

structure Presentation extends Seating S r G where
  proper : S.Proper r
  internal : ∀ e : G.E, S.Joins r (toSeating.ends (.inl (.inr e))) (toSeating.ends (.inr (.inr e)))
  input : ∀ i : slots x, S.peer r (toSeating.ends (.inl (.inl i))).1 = none
  output : ∀ i : slots y, S.peer r (toSeating.ends (.inr (.inl i))).1 = none

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Evaluating an ordered-span presentation

The extension of each internal assignment to all the pins is unique.
The proof includes loops and empty stations and does not divide by
the number of possible encodings.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open scoped Classical

variable {F : Type}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {a b c : S.Pin r}

theorem Joins.symm (h : S.Joins r a b) (p : S.Proper r) : S.Joins r b a :=
  ⟨(p _ _ h.1).1, h.2.symm⟩

theorem Joins.unique (h : S.Joins r a b) (k : S.Joins r a c) : b = c := by
  have he := Option.some.inj (h.1.symm.trans k.1)
  exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr (h.2.symm.trans k.2))

namespace Presentation
variable [Field F]
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (u : Val x)
variable (v : Val y)

def read (z : G.E → Bool) : S.Pin r → Bool :=
  Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) ∘ p.toSeating.ends.symm

theorem read_end (z : G.E → Bool) (t : G.End) :
    p.read u v z (p.toSeating.ends t) = Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) t := by
  simp only [read, Function.comp_apply, Equiv.symm_apply_apply]

def exterior (q : S.exposed r) := p.read u v (fun _ => false) q.val

theorem read_agrees (z : G.E → Bool) : S.Agrees r (p.exterior u v) (p.read u v z) := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
    change p.read u v z (p.toSeating.ends t) = p.read u v _ (p.toSeating.ends t)
    rw [read_end, read_end]
    rcases t with (i|e)|(i|e)
    · rfl
    · rw [(p.internal e).1] at h
      contradiction
    · rfl
    · rw [((p.internal e).symm p.proper).1] at h
      contradiction
  · intro q t h
    obtain ⟨i, rfl⟩ := p.toSeating.ends.surjective q
    rcases i with (i|e)|(i|e)
    · exact (by simpa [p.input i] using h.1 : False).elim
    · rw [h.unique (p.internal e), read_end, read_end]
      rfl
    · exact (by simpa [p.output i] using h.1 : False).elim
    · rw [h.unique ((p.internal e).symm p.proper), read_end, read_end]
      rfl

theorem read_injective : Function.Injective (p.read u v) := by
  intro z w h
  funext e
  have he := congrFun h (p.toSeating.ends (.inl (.inr e)))
  simpa only [read_end, Sum.elim_inl, Sum.elim_inr] using he

theorem read_surjective (w : S.Pin r → Bool) (hw : S.Agrees r (p.exterior u v) w) :
    ∃ z, p.read u v z = w := by
  let z e := w (p.toSeating.ends (.inl (.inr e)))
  refine ⟨z, funext fun q => ?_⟩
  obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
  rcases t with (i|e)|(i|e)
  · exact ((p.read_agrees u v z).1 ⟨_, p.input i⟩).trans (hw.1 ⟨_, p.input i⟩).symm
  · rw [read_end]; rfl
  · exact ((p.read_agrees u v z).1 ⟨_, p.output i⟩).trans (hw.1 ⟨_, p.output i⟩).symm
  · rw [read_end]
    exact hw.2 _ _ (p.internal e)

theorem table_eq (z : G.E → Bool) (w : G.V) :
    S.table r (p.vertex w) (p.read u v z ∘ S.port r (p.vertex w)) = G.vertex u v z w := by
  rw [p.sample, ← Transcript.sample_wires]
  apply congrArg (Transcript.sample _)
  funext i
  simp only [Function.comp_apply, ← p.toSeating.ends_at, read_end]
  rcases i with i | i
  · change Sum.elim _ _ (G.src ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.src ⟨w, i⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.dst ⟨w, i⟩ <;> rfl

theorem eval : S.eval r (p.exterior u v) = G.eval u v := by
  unfold Scheme.eval Diagram.eval
  symm
  refine Fintype.sum_of_injective (p.read u v) (p.read_injective u v) _ _ ?_ ?_
  · intro w hw
    exact ite_eq_right fun h => hw (p.read_surjective u v w h)
  · intro z
    rw [ite_eq_left (p.read_agrees u v z)]
    exact Fintype.prod_of_injective p.vertex p.vertex.injective _ _
      (fun i hi => p.vacant i hi _) (fun w => (p.table_eq u v z w).symm)

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Reordering a presented diagram

The original vertex names, internal edge names and exterior ends
are retained. Only the order of ports at each vertex changes.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Transcript

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)

def Directed : Prop :=
  ∀ t : G.End, S.direction r (p.toSeating.ends t).1 = t.isRight

theorem side (h : p.Directed) (v : G.V) (i : G.Port v) :
    S.direction r (p.vertex v, (p.pin v i).1) = i.isRight := by
  have he := h (G.portEquiv ⟨v, i⟩)
  rw [p.toSeating.ends_at] at he
  cases i <;> exact he

private theorem split {A B C D : Type} (e : A ⊕ B ≃ C ⊕ D)
    (h : ∀ i, (e i).isRight = i.isRight) :
    ∃ f : A ≃ C, ∃ g : B ≃ D, f.sumCongr g = e := by
  have l (a : A) : ∃ c, e (.inl a) = .inl c := by
    have hi := h (.inl a)
    cases he : e (.inl a) <;> simp_all
  have r (b : B) : ∃ d, e (.inr b) = .inr d := by
    have hi := h (.inr b)
    cases he : e (.inr b) <;> simp_all
  choose f hf using l
  choose g hg using r
  have he : Sum.map f g = e := by funext i; cases i <;> simp [hf, hg]
  have hk : Function.Bijective (Sum.map f g) := he.symm ▸ e.bijective
  obtain ⟨h₁, h₂⟩ := Sum.map_bijective.mp hk
  exact ⟨Equiv.ofBijective f h₁, Equiv.ofBijective g h₂, Equiv.ext (congrFun he)⟩

def stationTable (v : G.V) := (S.pattern r (p.vertex v)).orderedTable (p.vertex v).2.2

def stationPin (v : G.V) : Ports (p.stationTable v) ≃ S.LocalPin r (p.vertex v) :=
  (S.pattern r (p.vertex v)).orderedPin (p.vertex v).2.2

variable (h : p.Directed)

include h in
private theorem split_pin (v : G.V) :
    ∃ f : slots (p.stationTable v).1 ≃ slots (G.table v).1,
      ∃ g : slots (p.stationTable v).2.1 ≃ slots (G.table v).2.1,
        f.sumCongr g = (p.stationPin v).trans (p.pin v).symm := by
  apply split
  intro i
  rw [← p.side h, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (S.pattern r (p.vertex v)).pin_side _ i

private def left (v : G.V) := (p.split_pin h v).choose
private def right (v : G.V) := (p.split_pin h v).choose_spec.choose

def ordered : Diagram F x y where
  V := G.V
  E := G.E
  table := p.stationTable
  src := (Equiv.sigmaCongrRight (p.left h)).trans G.src
  dst := (Equiv.sigmaCongrRight (p.right h)).trans G.dst

private def seatOrdered : S.Seating r (p.ordered h) where
  vertex := p.vertex
  pin := p.stationPin
  cover := p.cover
  sample v t := ((S.pattern r (p.vertex v)).sample_ordered (p.vertex v).2.2 t).symm
  vacant := p.vacant

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Port order of a canonical presentation

On internal spans the two ends have the same offset. Consecutive
local offsets therefore advance the position on the remote side.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Transcript

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {S : Scheme F}
variable {r : S.format.obj}

namespace Presentation
variable {G : Diagram F x y}
variable (p : S.Presentation r G)

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Presenting a core with ordered unit bundles

One core station fits at a live occurrence. Opposite spans use the
same ordering of bits in the unit. The longer host names are shared
by all blocks, while each span uses only local indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring
open Packing
open scoped Classical

variable {F T : Type}
variable [Field F]
variable {x y : Wire}
variable {L : Fringe x y T}
variable {h u : ℕ}
variable (S : Scheme F)
variable (r : S.format.obj)
variable (G : HostNet F L h u)

def side (i : G.E) (t : Bool) := cond t (G.dst i) (G.src i)

def endBit (i : G.E) (t : Bool) (j : Fin u) : G.diagram.End :=
  let q := G.units.bits.symm (i, j)
  cond t (.inr (.inr q)) (.inl (.inr q))

def spanAt (host : G.V ↪ B S.m) (block : Cell h ↪ B S.h) (stub : G.E → Bool → B S.e)
    (i : G.E) (t : Bool) : S.Span :=
  ((host (side G i t), block (G.ix i), 0), stub i t)

def outgoing (p : S.Span) : Prop :=
  0 < S.width r p ∧ S.direction r p = false ∧ (S.peer r p).isSome

structure Posting extends S.Presentation r G.diagram where
  host : G.V ↪ B S.m
  block : Cell h ↪ B S.h
  stub : G.E → Bool → B S.e
  index : G.V → G.V → B S.d
  vertex_eq : ∀ v, vertex v = (host (G.units.place v).1, block (G.units.place v).2, 0)
  ordered : ∀ i t j, let p := toSeating.ends (endBit G i t j)
    p.1 = S.spanAt G host block stub i t ∧ p.2.val = j.val
  length : ∀ i t, S.width r (S.spanAt G host block stub i t) = u
  dir : ∀ i t, S.direction r (S.spanAt G host block stub i t) = t
  link : ∀ i t, let p := S.spanAt G host block stub i t
    (S.pattern r p.1).peer p.1.2.2 p.2 =
      some (index (side G i t) (side G i (!t)), 0, stub i (!t))

namespace Posting

variable {S r G}
variable (p : S.Posting r G)
variable (hu : 0 < u)

abbrev span := S.spanAt G p.host p.block p.stub

include hu in
theorem target (i : G.E) :
    (r (p.host (G.src i))).1 (p.index (G.src i) (G.dst i)) = p.host (G.dst i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1, peer, p.link] at he
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj he)

include hu in
theorem distinct {i j : G.E} (h : p.span i false = p.span j false) : i = j := by
  let t : Fin u := ⟨0, hu⟩
  have hi := p.ordered i false t
  have hj := p.ordered j false t
  have ht : p.toSeating.ends (endBit G i false t) = p.toSeating.ends (endBit G j false t) := by
    have hf := hi.1.trans (h.trans hj.1.symm)
    exact Sigma.ext hf ((Fin.heq_ext_iff (congrArg (S.width r) hf)).mpr (hi.2.trans hj.2.symm))
  have he := Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective ht))
  exact (Prod.mk.inj (G.units.bits.symm.injective he)).1

include hu in
theorem enumerates (w : S.Span) : S.outgoing r w ↔ ∃ i, p.span i false = w := by
  constructor
  · rintro ⟨hl, hd, hp⟩
    obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨w, ⟨0, hl⟩⟩
    have he : (p.toSeating.ends q).1 = w := congrArg Sigma.fst hq
    rcases q with (i|e)|(i|e)
    · rw [← he, p.input] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      exact ⟨i, (p.ordered i false j).1.symm.trans he⟩
    · rw [← he, p.output] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      have : p.span i true = w := (p.ordered i true j).1.symm.trans he
      rw [← this, p.dir] at hd
      cases hd
  · rintro ⟨i, rfl⟩
    unfold outgoing span
    rw [p.length, p.dir, peer, p.link]
    exact ⟨hu, rfl, rfl⟩

end Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Withdrawing zero-arity tables between contractions

Replace every such table by the scalar one. The original scalars
are multiplied into the transition weight, including when one is
zero. All wire, station and host indices remain unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}

abbrev Diagram.sweep (G : Diagram F x y) : Diagram F x y :=
  {G with table := fun v => ⟨(G.table v).1, (G.table v).2.1,
    fun a b => if G.arity v = 0 then 1 else (G.table v).2.2 a b⟩}

theorem Diagram.sweep_neutral (G : Diagram F x y) (v : G.V)
    (h : G.arity v = 0) (t : Transcript.Ports (G.table v) → Bool) :
    Transcript.sample (G.sweep.table v) t = 1 :=
  ite_eq_left h

namespace Packing

abbrev HostNet.sweep {T : Type} {L : Fringe x y T} {h u : ℕ}
    (G : HostNet F L h u) : HostNet F L h u :=
  {G with diagram := G.diagram.sweep, units :=
    ⟨G.units.place, G.units.bits, G.units.left, G.units.right⟩}

end Packing

namespace Assembly
open Coloring
open Packing

namespace Pattern
variable {d e k : ℕ}
variable (P : Pattern F d k e)

def empty (j : B k) := ∀ s, P.width j s = 0

def charge (j : B k) := if P.empty j then P.value j (fun _ _ => false) else 1

abbrev sweep := {P with value := fun j t => if P.empty j then 1 else P.value j t}

theorem after_sweep (j : B k) (t : (s : B e) → Fin (P.width j s) → Bool) :
    P.value j t = P.charge j * P.sweep.value j t := by
  by_cases h : P.empty j
  · simp only [charge, ite_eq_left h, mul_one]
    apply congrArg (P.value j)
    funext s i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq (h s))).elim
  · simp only [charge, ite_eq_right h, one_mul]

end Pattern

namespace Scheme
variable (S : Scheme F)
variable (r : S.format.obj)

abbrev sweep := {S with decode := fun i => (S.decode i).sweep}

def scalar (i : B S.ℓ) := ∏ j, (S.decode i).charge j

theorem sweep_eval (u : S.exposed r → Bool) :
    S.eval r u = Fmt.weight S.scalar r * S.sweep.eval r u := by
  have hc : Fmt.weight S.scalar r = ∏ v : S.Vtx, (S.pattern r v).charge v.2.2 := by
    simp only [Vtx, Fintype.prod_prod_type, pattern, Fmt.weight, scalar]
  unfold eval
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : S.Agrees r u y
  · rw [ite_eq_left h, ite_eq_left (show S.sweep.Agrees r u y from h), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (S.pattern r j).after_sweep j.2.2 _
  · rw [ite_eq_right h, ite_eq_right (show ¬ S.sweep.Agrees r u y from h), mul_zero]

variable {S r}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)

theorem Presentation.empty_iff (v : G.V) :
    (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 ↔ G.arity v = 0 := by
  have hc := Fintype.card_congr (p.pin v)
  simp only [Diagram.Port, LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots,
    Fintype.card_fin] at hc
  change G.arity v = ∑ s, S.width r (p.vertex v, s) at hc
  rw [hc, Finset.sum_eq_zero_iff]
  simp [Pattern.empty, width]

def Presentation.sweepSeats : S.sweep.Seating r G.sweep where
  vertex := p.vertex
  pin := p.pin
  cover := p.cover
  sample v t := by
    change (if (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 then 1 else S.table r _ t) =
      if G.arity v = 0 then 1 else Transcript.sample _ _
    simp only [p.empty_iff]
    exact congrArg (fun z => if G.arity v = 0 then 1 else z) (p.sample v t)
  vacant v hv t := by
    change (if (S.pattern r v).empty v.2.2 then 1 else S.table r v t) = 1
    exact ite_eq_left_iff.mpr (fun _ => p.vacant v hv t)

theorem Presentation.sweep_end (t : G.End) : p.sweepSeats.ends t = p.toSeating.ends t := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  change p.sweepSeats.ends (G.sweep.portEquiv ⟨v, i⟩) = _
  rw [Seating.ends_at, Seating.ends_at]
  rfl

def Presentation.sweep : S.sweep.Presentation r G.sweep where
  toSeating := p.sweepSeats
  proper := p.proper
  internal e := by erw [p.sweep_end, p.sweep_end]; exact p.internal e
  input i := by erw [p.sweep_end]; exact p.input i
  output i := by erw [p.sweep_end]; exact p.output i

def Posting.sweep {T : Type} {L : Fringe x y T} {h u : ℕ} {G : HostNet F L h u}
    (p : S.Posting r G) : S.sweep.Posting r G.sweep :=
  ⟨p.toPresentation.sweep, p.host, p.block, p.stub, p.index, p.vertex_eq, p.ordered, p.length, p.dir, p.link⟩

include p in
theorem Presentation.sweep_eval (a : Val x) (b : Val y) :
    G.eval a b = Fmt.weight S.scalar r * G.sweep.eval a b := by
  rw [← p.eval, ← p.sweep.eval]
  exact Scheme.sweep_eval S r _

end Scheme
end Assembly
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Taking the displayed spans as the core bundles

An arbitrary bijection grouping parallel edges can scramble the two
ends of a packet. Instead use the source span and its local bit
ordinal as the new bundle name and bit index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)

def wirePin (e : G.E) (t : Bool) : S.Pin r :=
  p.toSeating.ends (cond t (.inr (.inr e)) (.inl (.inr e)))

theorem wirePin_at (e : G.E) (t : Bool) :
    (p.wirePin e t).1.1 = p.vertex (cond t (G.target e) (G.source e)) := by
  have h (a : G.End) : (p.toSeating.ends a).1.1 = p.vertex (G.station a) := by
    obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective a
    rw [Seating.ends_at, G.station_port]
    rfl
  cases t <;> exact h _

theorem wirePin_peer (e : G.E) (t : Bool) :
    S.peer r (p.wirePin e t).1 = some (p.wirePin e (!t)).1 := by
  cases t
  · exact (p.internal e).1
  · exact (p.proper _ _ (p.internal e).1).1

theorem wirePin_dir (h : p.Directed) (e : G.E) (t : Bool) :
    S.direction r (p.wirePin e t).1 = t := by cases t <;> exact h _

variable {u : ℕ}
variable (hd : p.Directed)
variable (hu : p.Uniform u)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# The named exterior boundary of a presented diagram
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)

def outer : slots x ⊕ slots y → S.exposed r
  | .inl i => ⟨_, p.input i⟩
  | .inr i => ⟨_, p.output i⟩

theorem outer_bijective : Function.Bijective p.outer := by
  constructor
  · intro i j h
    have e := congrArg (fun z => p.toSeating.ends.symm z.val) h
    cases i <;> cases j <;> simp [outer] at e <;> simp [e]
  · rintro ⟨a, ha⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective a
    rcases t with (i|e)|(i|e)
    · exact ⟨.inl i, rfl⟩
    · rw [(p.internal e).1] at ha
      contradiction
    · exact ⟨.inr i, rfl⟩
    · rw [((p.internal e).symm p.proper).1] at ha
      contradiction

def boundary := Equiv.ofBijective p.outer p.outer_bijective

@[simp] theorem exterior_boundary (a : Val x) (b : Val y) (i : slots x ⊕ slots y) :
    p.exterior a b (p.boundary i) = Sum.elim (bits x a) (bits y b) i := by
  cases i <;> simp [boundary, outer, exterior, read_end]

include p in
theorem exposed_card : Fintype.card (S.exposed r) = wd x + wd y := by
  rw [← Fintype.card_congr p.boundary, Fintype.card_sum, card_slots, card_slots]

include p in
theorem fits {V k : ℕ} (h : 2 ^ S.m + wd x + wd y ≤ V) (hl : ∀ i, S.load r i ≤ 2 ^ k) :
    S.Fits r V k := by
  refine ⟨le_trans ?_ h, hl⟩
  have he : ∑ i, S.load r i = wd x + wd y := by
    rw [← p.exposed_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (S.owner r))]
    exact Fintype.card_sigma.symm
  calc
    _ ≤ ∑ i, (1 + S.load r i) := Finset.sum_le_sum fun i _ => by omega
    _ = _ := by simp [Finset.sum_add_distrib, he, add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end
