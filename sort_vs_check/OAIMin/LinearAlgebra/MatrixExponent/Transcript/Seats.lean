import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Present

section
/-!
# Canonical dyadic allocation

A slot contains a processor number or a sentinel larger than every
processor number. Ordering the slots of each capacity makes the assignment
unique. Otherwise the contraction could count a transcript several times.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Finset

def seats (P V j : ℕ) := min P (2 * V / 2 ^ j)

abbrev Slot (P V k : ℕ) := Σ j : Fin (k + 1), Fin (seats P V j.val)

def capacity {P V k : ℕ} (s : Slot P V k) := 2 ^ s.1.val

theorem card_slots (P V k : ℕ) : Fintype.card (Slot P V k) ≤ (k + 1) * P := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (k + 1), P := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

theorem sum_capacity (P V k : ℕ) : ∑ s : Slot P V k, capacity s ≤ (k + 1) * (2 * V) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Fin (k + 1), 2 * V := by
      apply sum_le_sum
      intro j _
      simp only [capacity, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    _ = _ := by simp

variable {P V k : ℕ}

theorem pow_clog_le_twice {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases h : 1 < x
  · have hlt := Nat.pow_pred_clog_lt_self 2 h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    rw [show Nat.clog 2 x = (Nat.clog 2 x).pred + 1 from (Nat.succ_pred_eq_of_pos hpos).symm, pow_succ']
    omega
  · have : x = 1 := by omega
    subst x
    decide

end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section
/-!
# Realizing a weighted sum of products

Each factor receives its own list of argument positions from a common
tape. Positions may be repeated or unused. Summation is over all private
bits, with multiplicity, in the ground field.
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type}
variable [Field F]
variable {a b : Wire}
variable {u s : ℕ}
variable {L : Set (Table F)}

theorem Wide.mono {k : Val a → Val b → F} (h : Wide F u L a b k s)
    {v : ℕ} {T : Set (Table F)} (hu : u ≤ v) (hL : L ⊆ T) : Wide F v T a b k s := by
  induction h with
  | empty => exact .empty
  | table _ _ _ hw h => exact .table _ _ _ (hw.trans hu) (h.imp_right fun ht => hL ht)
  | par _ _ ih ig => exact ih.par ig
  | comp _ _ ih ig => exact ih.comp ig
  | trace _ ih => exact ih.trace
  | pre _ hr ih => exact ih.pre hr
  | post _ hr ih => exact ih.post hr

theorem Net.includeWide {k : Val a → Val b → F} (h : Net F a b k s) (hu : 3 ≤ u) :
    ∃ t ≤ 4 * s, Wide F u L a b k t := by
  obtain ⟨t, ht, hw⟩ := h.wide
  exact ⟨t, ht, hw.mono hu (Set.empty_subset _)⟩

namespace Transcript

open Install

variable {I : Type}
variable [Fintype I]
variable (A : I → Wire)
variable (k : (i : I) → Val (A i) → F)
variable (cost : I → ℕ)

-- Collect the factor tables first. Duplicating the tape once per factor
-- would charge the entire tape even for a local read.
private theorem collect {c : Wire} (read : (i : I) → slots (A i) → slots c)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ (d : Wire) (r : slots d → slots c) (f : Val d → F) (t : ℕ),
      Wide F u L d .unit (fun x _ => f x) t ∧
      t ≤ ∑ i, cost i ∧ ∀ x, f (project r x) = ∏ i, k i (project (read i) x) := by
  classical
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨.unit, Empty.elim, fun _ => 1, 0, .empty, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d, r, f, t, hf, ht, he⟩ := ih
    obtain ⟨n, hn, hk⟩ := h i
    refine ⟨.pair (A i) d, Sum.elim (read i) r, fun x => k i x.1 * f x.2, n + t,
      (hk.par hf).post (.unit' _), by rw [Finset.sum_insert hi]; omega, ?_⟩
    intro x
    rw [Finset.prod_insert hi, ← he]
    rfl

variable {c : Wire}
variable (read : (i : I) → slots (A i) → slots (.pair (.pair a b) c))

def value (x : Val a) (y : Val b) :=
  ∑ z : Val c, ∏ i, k i (project (read i) ((x, y), z))

private theorem close (hu : 3 ≤ u) {v : ℕ} (f : Val (.pair (.pair a b) c) → F)
    (hf : Wide F u L (.pair (.pair a b) c) .unit (fun x _ => f x) v) :
    ∃ s ≤ v + 4 * (wd b + wd c), Wide F u L a b (fun x y => ∑ z : Val c, f ((x, y), z)) s := by
  obtain ⟨t, ht, cup⟩ := (Net.cup F b).includeWide (L := L) hu
  have ones (d : Wire) : Net F .unit d (fun _ _ => 1) (wd d) := by
    induction d with
    | bit => exact .table _ _ _ (by decide)
    | unit => exact .empty
    | pair _ _ ih ig => simpa only [wd, one_mul] using (ih.par ig).pre (.unit' _)
  obtain ⟨q, hq, free⟩ := (ones c).includeWide (L := L) hu
  have h₁ := ((hf.par free).pre (.unit' _)).trace
  have h₂ := (((h₁.par cup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + q + t, by omega, ?_⟩
  simpa only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h₂

theorem wide (hu : 3 ≤ u)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 9 * ∑ i, cost i, Wide F u L a b (value A k read) s := by
  obtain ⟨d, r, f, t, hf, ht, he⟩ := collect A k cost read h
  obtain ⟨n, hn, hp⟩ := project_net F r
  obtain ⟨v, hv, hp⟩ := hp.includeWide (L := L) hu
  have hall : Wide F u L (.pair (.pair a b) c) .unit
      (fun x _ => ∏ i, k i (project (read i) x)) (v + t) := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
      using hp.comp hf
  obtain ⟨s, hs, hw⟩ := close hu _ hall
  have hw' := hf.width
  simp only [wd] at hn hw'
  exact ⟨s, by omega, hw⟩

end Transcript
end OAI.LinearAlgebra.MatrixExponent
end

/-! # A fixed weighted transcript on named bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Install
open Classical

variable {F I X Y : Type}
variable [Field F]
variable [Fintype I]
variable [Fintype X]
variable [Fintype Y]
variable {Z : I → Type}
variable [∀ i, Fintype (Z i)]

/-- A value for each possible assignment, obtained by summing over all
hidden bits. Each local factor addresses the public or the hidden tape. -/
def weightedSum (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y)
    (x : X → Bool) : F :=
  ∑ y : Y → Bool, ∏ i, k i (Sum.elim x y ∘ read i)

/-- The cost here counts all ports, including both ends of every wire. -/
def WideWeight (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    {X : Type} (f : (X → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : X ≃ slots a), ∃ v ≤ m, Wide F u L a .unit (fun x _ => f (bits a x ∘ i)) v

variable {u : ℕ}
variable {L : Set (Table F)}

omit [Fintype X] in
theorem of_weight {f : (X → Bool) → F} {n : ℕ} (hu : 3 ≤ u) (h : Weight F f n) :
    WideWeight F u L f (4 * n) := by
  intro a i
  obtain ⟨w, hw, h⟩ := h a i
  obtain ⟨v, hv, h⟩ := h.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left 4 hw), h⟩

variable (k : (i : I) → (Z i → Bool) → F)
variable (read : (i : I) → Z i → X ⊕ Y)
variable (cost : I → ℕ)

theorem wide_sum (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    WideWeight F u L (weightedSum k read)
      (8 * (Fintype.card X + Fintype.card Y) + 9 * ∑ i, cost i) := by
  intro a ix
  let c := word (Fintype.card Y)
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  let A := fun i => word (Fintype.card (Z i))
  let iz (i : I) : Z i ≃ slots (word (Fintype.card (Z i))) := Fintype.equivOfCardEq (by simp)
  let f (i : I) (x : Val (A i)) := k i (bits (A i) x ∘ iz i)
  let place : X ⊕ Y → slots (.pair (.pair a .unit) c) :=
    Sum.elim (fun x => .inl (.inl (ix x))) (fun y => .inr (iy y))
  let r (i : I) := place ∘ read i ∘ (iz i).symm
  obtain ⟨s, hs, hv⟩ := wide A f cost r hu (fun i => h i _ (iz i))
  refine ⟨s, by simpa [wd, c, Fintype.card_congr ix] using hs, ?_⟩
  have he : value (a := a) (b := .unit) (c := c) A f r = fun x _ => weightedSum k read (bits a x ∘ ix) := by
    funext x t
    unfold value weightedSum
    let e := (bits c).trans (iy.symm.arrowCongr (Equiv.refl Bool))
    refine @Fintype.sum_equiv (Val c) (Y → Bool) F (valFintype c) _ _ e _ _ ?_
    intro y
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (k i)
    funext z
    simp only [Function.comp_apply, bits_project, r, Equiv.symm_apply_apply]
    cases read i z <;> rfl
  rwa [he] at hv

end OAI.LinearAlgebra.MatrixExponent.Transcript
end
