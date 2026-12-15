import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Vector
import Mathlib.Data.Fintype.EquivFin
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import Mathlib.Data.Fintype.Option
import OAIMin.LinearAlgebra.MatrixExponent.Control.BucketNet
import OAIMin.LinearAlgebra.MatrixExponent.Radix.WideTag
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.Array

/-! # Navigation on a symmetric host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

/-- Unused entries point to their own host. Flags distinguish padding
from actual self contacts. -/
structure Directory {V : Type} (N : V → Finset V) (m : ℕ) (d : ℕ := 3) where
  host : V ↪ B m
  nav : B m → B d → B m
  index : V → V → B d
  nav_link : ∀ v u, u ∈ N v → nav (host v) (index v u) = host u
  reciprocal : ∀ i j, nav i j ≠ i → ∃! k, nav (nav i j) k = i
  closed : ∀ v j, nav (host v) j ∈ Set.range host
  flags : B m → B d → Bool
  marks : ∀ v u, u ∈ N v ↔ ∃ k, nav (host v) k = host u ∧ flags (host v) k = true

def Directory.numbered {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m)
    (link : ∀ v, ↥(N v) ↪ B d) : Directory N m d := by
  let index (v u : V) := if h : u ∈ N v then link v ⟨u, h⟩ else 0
  let edge i j u := ∃ v, host v = i ∧ u ∈ N v ∧ index v u = j
  let nav i j := if h : ∃ u, edge i j u then host h.choose else i
  have found {i j} (h : ∃ u, edge i j u) : ∃ u, edge i j u ∧ nav i j = host u :=
    ⟨h.choose, h.choose_spec, dite_eq_left h⟩
  have moving {i j} (h : nav i j ≠ i) : ∃ u, edge i j u ∧ nav i j = host u :=
    found (by by_contra hn; exact h (dite_eq_right hn))
  have follow v u (h : u ∈ N v) : nav (host v) (index v u) = host u := by
    obtain ⟨w, ⟨v', hv, hw, he⟩, hn⟩ := found (i := host v) (j := index v u) ⟨u, v, rfl, h, rfl⟩
    have := host.injective hv
    subst v'
    simp only [index, dite_eq_left hw, dite_eq_left h] at he
    have : w = u := congrArg Subtype.val ((link v).injective he)
    rwa [this] at hn
  refine ⟨host, nav, index, follow, ?_, ?_, fun i j => decide (∃ u, edge i j u), ?_⟩
  · intro i j h
    obtain ⟨u, ⟨v, hv, hu, _⟩, hn⟩ := moving h
    refine ⟨index u v, by rw [hn]; exact (follow _ _ (hs _ _ hu)).trans hv, ?_⟩
    intro k hk
    obtain ⟨w, ⟨z, hz, _, he⟩, hw⟩ := moving (show nav (nav i j) k ≠ nav i j by rw [hk]; exact h.symm)
    rw [host.injective (hz.trans hn), host.injective (hw.symm.trans (hk.trans hv.symm))] at he
    exact he.symm
  · intro v j
    by_cases h : nav (host v) j = host v
    · exact ⟨v, h.symm⟩
    obtain ⟨u, _, hu⟩ := moving h
    exact ⟨u, hu.symm⟩
  · intro v u
    constructor
    · intro h
      exact ⟨index v u, follow _ _ h, decide_eq_true ⟨u, v, rfl, h, rfl⟩⟩
    · rintro ⟨j, hn, hf⟩
      obtain ⟨w, ⟨z, hz, hw, _⟩, he⟩ := found (of_decide_eq_true hf)
      rwa [host.injective hz, host.injective (he.symm.trans hn)] at hw

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Parallel networks on dependent families

Inputs and outputs carry disjoint named bit sets for each component.
Parallel realization uses the sum of the component budgets.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

variable {I : Type}
variable [Fintype I]

abbrev Fmt.pi (A : I → Format) : Format :=
  ⟨∀ i, (A i).obj, Σ i, (A i).pins,
    (Equiv.piCongrRight (fun i => (A i).code)).trans
      (Equiv.piCurry (fun i (_ : (A i).pins) => Bool)).symm⟩

@[simp] theorem Fmt.width_pi (A : I → Format) :
    (Fmt.pi A).width = ∑ i, (A i).width := Fintype.card_sigma

variable {F : Type}
variable [Field F]
variable {u : ℕ}
variable {L : Set (Table F)}

theorem Kernel.renamePins {A B C D : Format} {f : A.obj → B.obj → F}
    {g : C.obj → D.obj → F} {n : ℕ} (h : Kernel F u L A B f n)
    (e : A.pins ≃ C.pins) (d : B.pins ≃ D.pins)
    (hg : ∀ x y, f (A.code.symm (x ∘ e)) (B.code.symm (y ∘ d)) =
      g (C.code.symm x) (D.code.symm y)) : Kernel F u L C D g n := by
  intro a b i j
  have k := h a b (e.trans i) (d.trans j)
  simp only [view_apply, Equiv.coe_trans, ← Function.comp_assoc, hg] at k
  exact k

private def optionPins (A : Option I → Format) :
    (A none).pins ⊕ (Σ i, (A (some i)).pins) ≃ Σ i, (A i).pins where
  toFun
    | .inl x => ⟨none, x⟩
    | .inr ⟨i, x⟩ => ⟨some i, x⟩
  invFun
    | ⟨none, x⟩ => .inl x
    | ⟨some i, x⟩ => .inr ⟨i, x⟩
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, x⟩ <;> rfl

theorem Kernel.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj → F}
    {m : I → ℕ} (h : ∀ i, Kernel F u L (A i) (B i) (f i) (m i)) :
    Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i) := by
  refine Fintype.induction_empty_option (P := fun I => ∀ (A B : I → Format)
    (f : (i : I) → (A i).obj → (B i).obj → F) (m : I → ℕ),
    (∀ i, Kernel F u L (A i) (B i) (f i) (m i)) →
      Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i))
    ?_ ?_ ?_ I A B f m h
  · intro J I _ e ih A B f m h
    let _ := Fintype.ofEquiv I e.symm
    have k := ih (fun j => A (e j)) (fun j => B (e j)) (fun j => f (e j))
      (fun j => m (e j)) (fun j => h (e j))
    rw [e.sum_comp] at k
    refine k.renamePins (e.sigmaCongrLeft (β := fun i => (A i).pins))
      (e.sigmaCongrLeft (β := fun i => (B i).pins)) ?_
    intro x y
    exact e.prod_comp (fun i => f i ((Fmt.pi A).code.symm x i) ((Fmt.pi B).code.symm y i))
  · intro A B f m h
    let emp (C : PEmpty → Format) : (Fmt.pi C).pins ≃ slots .unit :=
      ⟨fun x => x.1.elim, Empty.elim, fun x => x.1.elim, fun x => Empty.elim x⟩
    refine Kernel.of_layout (emp A) (emp B) ⟨0, Nat.zero_le _, ?_⟩
    simpa using (Wide.empty (K := F) (u := u) (labels := L))
  · intro J _ ih A B f m h
    have k := ih (fun j => A (some j)) (fun j => B (some j)) (fun j => f (some j))
      (fun j => m (some j)) (fun j => h (some j))
    rw [Fintype.sum_option]
    refine ((h none).par k).renamePins (optionPins A) (optionPins B) ?_
    intro x y
    rw [Fintype.prod_option]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Weighted deterministic maps on a common set of labels

Weights can encode rejection as well as field scalars withdrawn
during intermediate contractions. They multiply under composition.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical
variable {F : Type}
variable [Field F]
variable {A B C D : Format}
variable {u m n : ℕ}
variable {L : Set (Table F)}

def Action (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (w : A.obj → F) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then w x else 0) m

def lookup (F : Type) (A B : Format) (f : A.obj → B.obj → F) : Table F :=
  ⟨word A.width, word B.width, fun x y => f (view A (names A) x) (view B (names B) y)⟩

theorem Kernel.lookup {f : A.obj → B.obj → F} (hu : A.width + B.width ≤ u)
    (hl : Assembly.lookup F A B f ∈ L) : Kernel F u L A B f (1 + A.width + B.width) := by
  apply Kernel.of_layout (names A) (names B)
  exact ⟨_, by simp [add_assoc], .table _ _ _ (by simpa using hu) (.inr hl)⟩

theorem Kernel.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj → F)
    (h : ∀ i, Kernel F u L A B (f i) m) :
    Kernel F u L (.vec t A) (.vec t B) (fun x y => ∏ i, f i (x i) (y i)) (2 ^ t * m) := by
  have hs := Kernel.family (A := fun _ => A) (B := fun _ => B) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  exact hs.renamePins (Equiv.sigmaEquivProd _ _) (Equiv.sigmaEquivProd _ _) fun _ _ => rfl

namespace Action
variable {f : A.obj → B.obj}
variable {w : A.obj → F}

theorem of_map (h : Map F u L A B f m) : Action F u L A B f (fun _ => 1) m := h

theorem comp {g : B.obj → C.obj} {v : B.obj → F}
    (h : Action F u L A B f w m) (k : Action F u L B C g v n) :
    Action F u L A C (g ∘ f) (fun x => w x * v (f x)) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  have hh := Kernel.comp h k
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  simpa only [Action, Function.comp_apply, mul_ite, mul_zero] using hh

theorem par {g : C.obj → D.obj} {v : C.obj → F} (h : Action F u L A B f w m)
    (k : Action F u L C D g v n) :
    Action F u L (.pair A C) (.pair B D) (Prod.map f g) (fun x => w x.1 * v x.2) (m + n) := by
  have hh := Kernel.par h k
  simp only [ite_mul, zero_mul] at hh
  simpa only [Action, Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, mul_ite, mul_zero] using hh

theorem pre {g : C.obj → A.obj} (h : Action F u L A B f w m) (k : Map F u L C A g n) :
    Action F u L C B (f ∘ g) (w ∘ g) (n + m) := k.then_kernel h

theorem post {g : B.obj → C.obj} (h : Action F u L A B f w m) (k : Map F u L B C g n) :
    Action F u L A C (g ∘ f) w (m + n) := by
  simpa only [mul_one] using h.comp (of_map k)

theorem vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (w : Coloring.B t → A.obj → F)
    (h : ∀ i, Action F u L A B (f i) (w i) m) :
    Action F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (fun x => ∏ i, w i (x i)) (2 ^ t * m) := by
  have hk := Kernel.vec _ h
  unfold Action
  convert hk using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end Action

theorem Map.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (h : ∀ i, Map F u L A B (f i) m) :
    Map F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (2 ^ t * m) := by
  have he := Action.vec f _ (fun i => Action.of_map (h i))
  simp only [Finset.prod_const_one] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Partial computation on encoded states

Only reachable records need to be checked. Auxiliary data may be
kept by charging its actual width. Zero weight rejects a branch.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {u m n : ℕ}
variable {L : Set (Table F)}
variable {I J : Type*}
variable {A B C D : Format}

def Computes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (x : I → A.obj) (y : I → B.obj) (w : I → F) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L A B f m ∧ ∀ i v, f (x i) v = if y i = v then w i else 0

namespace Computes

variable {x : I → A.obj}
variable {y : I → B.obj}
variable {z : I → C.obj}
variable {w v : I → F}

theorem restrict (h : Computes F u L A B x y w m) (j : J → I) :
    Computes F u L A B (x ∘ j) (y ∘ j) (w ∘ j) m :=
  let ⟨f, k, he⟩ := h
  ⟨f, k, fun i => he (j i)⟩

theorem mono (h : Computes F u L A B x y w m) (hm : m ≤ n) :
    Computes F u L A B x y w n :=
  let ⟨f, k, he⟩ := h
  ⟨f, k.mono hm, he⟩

theorem comp (h : Computes F u L A B x y w m) (k : Computes F u L B C y z v n) :
    Computes F u L A C x z (fun i => w i * v i) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.comp hg, fun i t => ?_⟩
  simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hg', mul_ite, mul_zero]

theorem par {q : I → D.obj} (h : Computes F u L A B x y w m) (k : Computes F u L C D z q v n) :
    Computes F u L (.pair A C) (.pair B D) (fun i => (x i, z i)) (fun i => (y i, q i))
      (fun i => w i * v i) (m + n) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.par hg, fun i t => ?_⟩
  simp only [he, hg', ite_mul, zero_mul]
  simp only [Prod.ext_iff, ite_and, mul_ite, mul_zero]

theorem of_action {f : A.obj → B.obj} {p : A.obj → F} (h : Action F u L A B f p m)
    (hf : ∀ i, f (x i) = y i) (hp : ∀ i, p (x i) = w i) : Computes F u L A B x y w m :=
  ⟨_, h, fun i t => by simp only [hf, hp]⟩

theorem of_map {f : A.obj → B.obj} (h : Map F u L A B f m)
    (hf : ∀ i, f (x i) = y i) : Computes F u L A B x y (fun _ => 1) m :=
  of_action (Action.of_map h) hf (fun _ => rfl)

theorem pair (hu : 3 ≤ u) (h : Computes F u L A B x y w m) (k : Computes F u L A C x z v n) :
    Computes F u L A (.pair B C) x (fun i => (y i, z i)) (fun i => w i * v i)
      (20 * A.width + (m + n)) := by
  have c : Circuit F A (.pair A A) (fun a => (a, a)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro a (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  have cp := of_map (L := L) (x := x) (Map.circuit hu c) (fun _ => rfl)
  have hh := cp.comp (h.par k)
  simpa only [one_mul, ← mul_assoc, show 4 * 5 = 20 by decide] using hh

end Computes
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# A controlled permutation of wide records

The tag order on the binary tree may differ from the numerical
order of addresses. A fixed permutation of the source slots
reconciles the two orders without any gates.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open Install
open scoped Classical

variable {F : Type}
variable [Field F]
variable {j v m : ℕ}

theorem labeled_perm {A D : Type} (name : B j ≃ A) (a : B j → A)
    (x y : B j → D) :
    (List.ofFn (fun i => (a i, y i))).Perm (List.ofFn (fun i => (name i, x i))) ↔
      Function.Bijective a ∧ ∀ i, y i = x (name.symm (a i)) := by
  constructor
  · intro h
    have he := h.map Prod.fst
    simp only [List.map_ofFn, Function.comp_def] at he
    have hi := List.nodup_ofFn.mp (he.symm.nodup (List.nodup_ofFn.mpr name.injective))
    have hh : Function.Surjective a := by
      intro k
      exact List.mem_ofFn.mp (he.symm.subset (List.mem_ofFn.mpr ⟨name.symm k, name.apply_symm_apply _⟩))
    refine ⟨⟨hi, hh⟩, fun i => ?_⟩
    obtain ⟨l, hl⟩ := List.mem_ofFn.mp (h.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [← (Prod.mk.inj hl).1, name.symm_apply_apply]
    exact (Prod.mk.inj hl).2.symm
  · rintro ⟨ha, h⟩
    let e := (Equiv.ofBijective a ha).trans name.symm
    have he : (fun i => (a i, y i)) = (fun i => (name i, x i)) ∘ e := by
      funext i
      exact Prod.ext (name.apply_symm_apply _).symm (h i)
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

abbrev PermBus (j v : ℕ) :=
  (B j × slots (word v)) ⊕ (B j × (slots (word j) ⊕ slots (word v)))

def PermBus.address (z : PermBus j v → Bool) (i : B j) :=
  Control.decode j (fun p => z (.inr (i, .inl p)))

def PermBus.valid (z : PermBus j v → Bool) : Prop :=
  Function.Bijective (address z) ∧ ∀ i p, z (.inr (i, .inr p)) = z (.inl (address z i, p))

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Tagged exchange on a vector of records with an arbitrary bit format -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open Install
open scoped Classical

variable {F : Type}
variable [Field F]
variable {j v m u : ℕ}
variable {L : Set (Table F)}
variable (A : Format)

abbrev exchangeIn (j : ℕ) := (Perm j).pair (.vec j A)
abbrev exchangeOut (j : ℕ) := Format.vec j A

def exchange (F : Type) [Field F] (x : (exchangeIn A j).obj) (y : (exchangeOut A j).obj) : F :=
  if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0

def exchangeCheck (F : Type) [Field F] (z : (exchangeIn A j).pins ⊕ (exchangeOut A j).pins → Bool) :=
  exchange A F ((exchangeIn A j).code.symm (z ∘ Sum.inl)) ((exchangeOut A j).code.symm (z ∘ Sum.inr))

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# A common interface for exchanging wide records

The compression argument uses a trivalent tagged permutation.
The many-list descent can instead spend a sorting table. Both
realizations have the same bit-level correctness condition.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

def Access (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) (j v n : ℕ) : Prop :=
  ∀ A : Format, A.width ≤ v →
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F) (4 * n + 1000 * 2 ^ j * (j + v + 1))

variable {F : Type}
variable [Field F]
variable {u j v n : ℕ}
variable {L : Set (Table F)}

theorem Access.widen {u' : ℕ} {L' : Set (Table F)} (h : Access F u L j v n)
    (hu : u ≤ u') (hL : L ⊆ L') : Access F u' L' j v n :=
  fun A ha => (h A ha).widen hu hL

end OAI.LinearAlgebra.MatrixExponent.Assembly
end
