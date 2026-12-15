import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Diagonal.Input
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Seats
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.ColumnNetwork
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement

section
/-! # Removing scalar stations from a diagram -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type}
variable {a b : Wire}
variable (G : Diagram F a b)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-! # Independent copies of a directed network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical
open Diagonal

variable {F I : Type}
variable {n : ℕ}
variable {a b : Wire}
variable (G : Diagram F a b)
variable (c : I ≃ Fin n)

private def collect (Z : G.V → Type) : (Σ q : I × G.V, Z q.2) ≃ I × (Σ v, Z v) where
  toFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E) :
    (Σ q : I × G.V, Z q.2) ≃ slots (copies d n) ⊕ (I × G.E) :=
  (G.collect Z).trans <| ((Equiv.refl I).prodCongr p).trans <|
    (Equiv.prodSumDistrib _ _ _).trans <|
      (((c.prodCongr (.refl _)).trans (port d n).symm).sumCongr (.refl _))

abbrev replicate [Fintype I] : Diagram F (copies a n) (copies b n) where
  V := I × G.V
  E := I × G.E
  table v := G.table v.2
  src := G.io c a (fun v => slots (G.table v).1) G.src
  dst := G.io c b (fun v => slots (G.table v).2.1) G.dst

private theorem read_io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E)
    (x : Fin n → Val d) (z : I → G.E → Bool) (i : I) (v : G.V) (t : Z v) :
    Sum.elim (bits (copies d n) (bundle d n x)) (Function.uncurry z)
      (G.io c d Z p ⟨(i, v), t⟩) = Sum.elim (bits d (x (c i))) (z i) (p ⟨v, t⟩) := by
  change Sum.elim _ _ (Sum.map _ _ (Equiv.prodSumDistrib I _ _ (i, p ⟨v, t⟩))) = _
  cases p ⟨v, t⟩ with
  | inl s =>
    change bits (copies d n) (bundle d n x) ((port d n).symm (c i, s)) = _
    simp [bits_bundle]
  | inr e => rfl

private theorem bundle_surj (d : Wire) (n : ℕ) : Function.Surjective (bundle d n) := by
  intro x
  let v := fun i => (bits d).symm (fun s => bits (copies d n) x ((port d n).symm (i, s)))
  refine ⟨v, (bits _).injective (funext fun s => ?_)⟩
  simp only [bits_bundle, v, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

variable [Fintype I]

@[simp] theorem source_replicate (i : I) (e : G.E) :
    (G.replicate c).source (i, e) = (i, G.source e) := rfl

@[simp] theorem target_replicate (i : I) (e : G.E) :
    (G.replicate c).target (i, e) = (i, G.target e) := rfl

theorem vertex_replicate (x : Fin n → Val a) (y : Fin n → Val b) (z : I → G.E → Bool)
    (i : I) (v : G.V) :
    (G.replicate c).vertex (bundle a n x) (bundle b n y) (Function.uncurry z) (i, v) =
      G.vertex (x (c i)) (y (c i)) (z i) v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · exact G.read_io c a _ G.src x z i v t
  · exact G.read_io c b _ G.dst y z i v t

private theorem eval_curry [Field F] {E : Type} [Fintype E] (e : G.E ≃ I × E) (x : Val a) (y : Val b) :
    G.eval x y = ∑ z : I → E → Bool, ∏ v, G.vertex x y (Function.uncurry z ∘ e) v := by
  let q := (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry I E Bool)
  unfold eval
  rw [← q.symm.sum_comp]
  rfl

theorem eval_replicate [Field F] : (G.replicate c).eval = power G.eval n := by
  funext x y
  obtain ⟨X, rfl⟩ := bundle_surj _ _ x
  obtain ⟨Y, rfl⟩ := bundle_surj _ _ y
  rw [power_bundle, ← c.prod_comp]
  rw [eval_curry (G.replicate c) (I := I) (E := G.E) (Equiv.refl _)]
  unfold eval
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl
    (fun v _ => G.vertex_replicate c X Y z i v))

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section
/-! # Deterministic circuits with a specified set of additional tables -/

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type}
variable [Field F]

def DWide (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ s ≤ m, Wide F u L a b (fun x y => if f x = y then 1 else 0) s

namespace DWide
variable {u m n : ℕ}
variable {L : Set (Table F)}
variable {a b c d : Wire}
variable {f : Val a → Val b}

theorem mono (h : DWide F u L a b f m) (hv : m ≤ n) : DWide F u L a b f n :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs.trans hv, hw⟩

theorem pre {g : Val b → Val c} (h : DWide F u L b c g m) (k : Rewire a b f) :
    DWide F u L a c (fun x => g (f x)) m :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs, hw.pre k⟩

theorem post {g : Val b → Val c} (h : DWide F u L a b f m) (k : Rewire b c g) :
    DWide F u L a c (fun x => g (f x)) m := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨_, hk, he⟩ := k.inverse
  exact ⟨s, hs, by simpa only [he] using hw.post hk⟩

theorem comp {g : Val b → Val c} (h : DWide F u L a b f m) (k : DWide F u L b c g n) :
    DWide F u L a c (fun x => g (f x)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using hw.comp hv

theorem par {g : Val c → Val d} (h : DWide F u L a b f m) (k : DWide F u L c d g n) :
    DWide F u L (.pair a c) (.pair b d) (fun x => (f x.1, g x.2)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using hw.par hv

theorem of_dnet (hu : 3 ≤ u) (h : DNet F a b f m) : DWide F u L a b f (4 * m) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨v, hv, hv'⟩ := hw.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left _ hs), hv'⟩

theorem many (h : DWide F u L a b f m) (t : ℕ) :
    DWide F u L (copies a t) (copies b t) (mapCopies f t) (t * m) := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _, Wide.empty⟩
  | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * m)]; exact h.par ih

def columnModel (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) : Columns.Model :=
  ⟨DWide F u L, pre, post, comp, mono⟩

end DWide
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Padding ordered bundles of parallel wires

Collect the bits between each ordered pair of stations, then extend
their binary word by zeros. Empty bundles remain empty.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Finset
open Sphere.Layout
open scoped Classical

variable {F : Type}
variable {a b : Wire}
variable (G : Diagram F a b)

def padWidth (R n : ℕ) : ℕ := n + if R ∣ n then 0 else R - n % R

@[simp] theorem padWidth_zero (R : ℕ) : padWidth R 0 = 0 := by simp [padWidth]

variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
