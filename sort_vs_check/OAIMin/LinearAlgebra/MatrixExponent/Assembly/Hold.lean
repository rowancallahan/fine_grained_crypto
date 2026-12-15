import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Add
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.VectorSort
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Matching
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute

section
/-!
# Gathering pointers for packed intervals

Each record gives an inclusive start, exclusive end, and translation
modulo the address space. Empty or reversed intervals are inactive.
After sorting the starts, all queries run a parallel binary search.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section
variable {h j k : ℕ}

abbrev span (k : ℕ) := Format.pair (.addr k) (.pair (.addr k) (.addr k))

def key (v : (span k).obj) : B k := if v.1 < v.2.1 then v.1 else ⊤

def extend {j t : ℕ} (h : j ≤ t) : B j → B t := Fin.castLE (Nat.pow_le_pow_right (by decide) h)

def shrink (j : ℕ) (i : B h) : B j := ⟨i.val % 2 ^ j, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem shrink_extend {t : ℕ} (h : j ≤ t) (a : B j) : shrink j (extend h a) = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-!
# Carrying a public tape across the entire computation

Some protocols transport the physical payload only at termination.
Compose the control kernels first, and add a *single* identity on
the public tape. Its cost is independent of the number of stages.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {X Y : Snapshot.{v} F x y}
variable {u s : ℕ}
variable {L : Set (Table F)}

def Snapshot.hold (X : Snapshot.{v} F x y) (D : Format) (f : Val x → Val y → D.obj) :
    Snapshot.{v} F x y where
  state := X.state
  eval := X.eval
  port := X.port.pair D
  encode i a b := (X.encode i a b, f a b)

abbrev Snapshot.public (X : Snapshot.{v} F x y) : Snapshot.{v} F x y :=
  X.hold (.wire (.pair x y)) (fun a b => (a, b))

theorem Transforms.hold (h : Transforms F u L X Y s) (hu : 3 ≤ u) (D : Format)
    (f : Val x → Val y → D.obj) :
    Transforms F u L (X.hold D f) (Y.hold D f) (s + 4 * D.width) := by
  obtain ⟨k, hk, he⟩ := h
  have hid := Map.circuit (L := L) hu (Circuit.id F D)
  refine ⟨_, hk.par hid, fun i => ?_⟩
  change X.state at i
  obtain ⟨I, _, q, c, hq, hs⟩ := he i
  refine ⟨I, inferInstance, q, c, hq, ?_⟩
  rintro a b ⟨t, v⟩
  change k (X.encode i a b) t * (if f a b = v then 1 else 0) =
    ∑ j, @ite F ((Y.encode (q j) a b, f a b) = (t, v)) (Classical.propDecidable _) (c j) 0
  rw [hs]
  by_cases h : f a b = v <;> simp [h, Prod.mk.injEq]

theorem Finishes.widen (h : Finishes F u L X s) {v : ℕ} {T : Set (Table F)}
    (hu : u ≤ v) (hL : L ⊆ T) : Finishes F v T X s :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hL, he⟩

theorem Snapshot.public_start (X : Snapshot.{v} F x y) (i : X.state)
    (c : X.port.obj) (hc : ∀ a b, X.encode i a b = c) (hu : 3 ≤ u) :
    Map F u L (.wire (.pair x y)) X.public.port (fun z => X.public.encode i z.1 z.2)
      (4 * (wd x + wd y + 34 * X.public.port.width)) := by
  have h : Install.Depends (X.public.port.code ∘ (fun z => X.public.encode i z.1 z.2) ∘
      (bits (.pair x y)).symm) 1 := by
    rintro (j|j)
    · refine ⟨∅, by simp, fun a b _ => ?_⟩
      change X.port.code (X.encode i _ _) j = X.port.code (X.encode i _ _) j
      rw [hc, hc]
    · refine ⟨{j}, by simp, fun a b he => ?_⟩
      change bits (.pair x y) ((bits (.pair x y)).symm a) j = bits (.pair x y) ((bits (.pair x y)).symm b) j
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he _ (by simp)
  apply Map.circuit hu
  have hk := h.bnet F
  rw [card_slots] at hk
  exact hk

theorem Transforms.public_end (h : Transforms F u L X Y s) {m : ℕ} (hu : 3 ≤ u)
    (stop : Finishes F u L Y.public m) (i : X.state) (c : X.port.obj)
    (hc : ∀ a b, X.encode i a b = c) :
    ∃ n ≤ 150 * (X.port.width + wd x + wd y) + s + m, Wide F u L x y (X.eval i) n := by
  have held := h.hold hu (.wire (.pair x y)) fun a b => (a, b)
  obtain ⟨n, hn, hnet⟩ := Finishes.start (X := X.public) hu i (X.public_start i c hc hu) (held.finish stop)
  refine ⟨n, hn.trans ?_, hnet⟩
  change 4 * (wd x + wd y + 34 * (X.port.pair (.wire (.pair x y))).width) +
    (s + 4 * (Format.wire (.pair x y)).width + m) + 4 * wd y ≤ _
  rw [Format.width_pair]
  rw [show (Format.wire (.pair x y)).width = wd x + wd y from card_slots (.pair x y)]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

section
/-! Parallel binary search on a vector of sorted addresses. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section
variable (F : Type)
variable [Field F]
variable {h k t : ℕ}

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-!
# Computing the status masks for a frozen core

Read the status of each neighbor once, then duplicate the short
mask at each block. The label serialization only permutes bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring

variable {F : Type}
variable [Field F]
variable (S : Scheme F)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Deterministic grouping and coloring

The chosen mixer minimizes the number of splits. The affine coloring
maximizes the number of matched units for this grouping. Unused
host positions have score zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Packing
open Coloring
open Finset
open scoped Classical

variable {X : Type}
variable [Fintype X]
variable {b k d : ℕ}

def ballots (f : X ↪ B b) (s : B k → X → B d) (i : B k) (j : B b) :=
  Function.extend f (s i) (fun _ => 0) j

theorem ballots_total (f : X ↪ B b) (s : B k → X → B d) (i : B k) :
    (∑ j, (ballots f s i j).val) = ∑ x, (s i x).val := by
  rw [← sum_subset (subset_univ (univ.map f)), sum_map]
  · simp [ballots, f.injective.extend_apply]
  · intro z _ hz
    have h : z ∉ Set.range f := by simpa using hz
    simp only [ballots, Function.extend_apply' _ _ _ h, Fin.val_zero]

def colorIndex (k : ℕ) : B (k + 1) ≃ Color k :=
  Fintype.equivOfCardEq (by simp [Color, Cell, pow_succ])

namespace Scheme.Posting

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y : Wire}
variable {L : Fringe x y T}
variable {u h : ℕ}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {G : HostNet F L h u}
variable (p : S.Posting r G)
variable (hu : 0 < u)
variable (a : ℕ)
variable (ha : a ≤ h)
variable {Δ D k : ℕ}
variable {B' : ℝ}
variable (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

def colorScore (c : B (h - a + 1)) (v : G.V × Cell a) : B (h - a + S.e + 1) :=
  let row := Match.rows (p.records a ha g (colorIndex _ c) v)
  ⟨(univ.filter fun i => row.control.1 i).card, by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ, Fintype.card_fin, pow_succ]
    have : 0 < (2 : ℕ) ^ (h - a + S.e) := by positivity
    omega⟩

def color (f : G.V × Cell a ↪ B b) :=
  colorIndex (h - a) (elect ⊤ (ballots f (p.colorScore a ha g)))

theorem score_optimal (f : G.V × Cell a ↪ B b) (c : Color (h - a)) :
    p.score a ha g c ≤ p.score a ha g (p.color a ha g f) := by
  have he := elect_max (ballots f (p.colorScore a ha g)) ((colorIndex (h - a)).symm c)
  rw [ballots_total, ballots_total] at he
  change p.score a ha g ((colorIndex (h - a)) ((colorIndex (h - a)).symm c)) ≤ _ at he
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem elected_matching (f : G.V × Cell a ↪ B b) (σ : ℝ) (hB : 0 < B')
    (bounds : G.Bounded Δ D B') (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B' * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ m : Matchings a ha g, m.color = p.color a ha g f ∧ p.Controls hu a ha g m ∧
      (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (m.count : ℝ) := by
  obtain ⟨m, hm, hc⟩ := p.matching hu a ha g σ hB bounds hbins slack
  obtain ⟨t, ht, ctl⟩ := p.all_colors hu a ha g (p.color a ha g f)
  refine ⟨t, ht, ctl, hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  rw [Nat.cast_le, ← p.match_score hu a ha g m hm, ← p.match_score hu a ha g t ctl, ht]
  exact p.score_optimal a ha g f _

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! The bucket ordinal is the occurrence rank in the vector of dyadic levels. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank

open Coloring
variable {h k V l : ℕ}

def code (x : B k) : B k :=
  ⟨Nat.clog 2 x.val, (Nat.clog_le_of_le_pow x.isLt.le).trans_lt Nat.lt_two_pow_self⟩

def assign (x : B h → B k) (i : B h) := (code (x i), groupRank (code ∘ x) i)

end OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank
end

/-! Near-linear circuit for assigning the ordered slots of a payload bank. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank
open Coloring

variable {k : ℕ}

variable (F : Type)
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank
end

/-!
# Distributing host records to dyadic slots

At each level, sort a one-bit key stably. The hosts of that level
come first, in increasing input order. Replace all inactive rows
by the padding value and retain the physical bucket's prefix.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute

open Coloring
open Transcript

variable {m w V k : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
end

/-! Only the address metadata passes through comparison sorting. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
open Coloring
open scoped Classical

variable (F : Type)
variable [Field F]
variable {m w : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
end

/-! Each level uses a single controlled exchange of whole records. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
open Coloring
open Transcript
open scoped Classical

variable {F : Type}
variable [Field F]
variable {m w V k u v c : ℕ}
variable {L : Set (Table F)}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
end
