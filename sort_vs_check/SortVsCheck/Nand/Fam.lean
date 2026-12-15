module

public import SortVsCheck.Nand.Lower

/-!
# SIDE STATEMENT: NAND basis. Family framework counting FUNCTIONS

`SortFamBound` (B2) counts classes up to complement, with constants, projections and negated
projections free. In the NAND-only basis negation is a gate, so the right measure counts
exact functions.

* `NSL S`: NAND-closed straight-line family: every member is the NAND of two wires (constant,
  projection, or an earlier member).
* `M S`: number of members that are not constants or projections (a negated projection counts).
* `NandFamBound n w B`: every NAND-closed family containing the outputs of a sorter of `n` keys of
  `w` bits has `M S ≥ B`.

Proved here: a NAND circuit gives such a family (`nsl_gateSet`), a family bound is a circuit bound
(`size_of_nandFamBound`), every B2 family bound is a NAND family bound (`nandFamBound_of_sortFamBound`),
and the exact relation `N S + NegLit S ≤ M S` (classes plus negated-projection members).

NOT proved (named open Prop `NandKeyStep6`): a per-key gain of `6 * w` in the function count; the
conditional separation `strictSeparationNand_of_keyStep6` shows what it would give.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

open scoped Classical

/-! ### NAND-closed families and the function count -/

/-- NAND-closed straight-line family: members are NANDs of two wires. -/
inductive NSL {m : ℕ} : Finset (BF m) → Prop
  | empty : NSL ∅
  | step {S : Finset (BF m)} (u v : BF m) :
      NSL S → IsWire S u → IsWire S v → NSL (insert (nd u v) S)

theorem NSL.sl {m : ℕ} {S : Finset (BF m)} (h : NSL S) : SL S := by
  induction h with
  | empty => exact SL.empty
  | step u v _ hu hv ih => exact SL.step (fun a b => !(a && b)) u v ih hu hv

/-- Number of members that are neither constants nor projections (negated projections count). -/
noncomputable def M {m : ℕ} (S : Finset (BF m)) : ℕ := (S.filter fun f => ¬ Atom f).card

/-- Members that are negated projections (trivial but not free in the NAND basis). -/
noncomputable def NegLit {m : ℕ} (S : Finset (BF m)) : ℕ :=
  (S.filter fun f => Triv f ∧ ¬ Atom f).card

theorem N_le_filter {m : ℕ} (S : Finset (BF m)) : N S ≤ (S.filter fun f => ¬ Triv f).card := by
  unfold N
  have : (S.image norm).filter (fun f => ¬ Triv f) =
      (S.filter fun f => ¬ Triv f).image norm := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hg⟩
      exact ⟨f, ⟨hf, fun h => hg (triv_norm.2 h)⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hT⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, fun h => hT (triv_norm.1 h)⟩
  rw [this]
  exact Finset.card_image_le

/-- Classes plus negated projections are at most the function count. -/
theorem N_add_negLit_le_M {m : ℕ} (S : Finset (BF m)) : N S + NegLit S ≤ M S := by
  have h1 := N_le_filter S
  have hsplit : M S = (S.filter fun f => ¬ Atom f ∧ ¬ Triv f).card + NegLit S := by
    unfold M NegLit
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hT : Triv f <;> simp [hT]
    · rw [Finset.disjoint_filter]
      intro f _ h1 h2
      exact h1.2 h2.1
  have hsub : (S.filter fun f => ¬ Triv f) ⊆ S.filter fun f => ¬ Atom f ∧ ¬ Triv f := by
    intro f hf
    simp only [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, fun ha => hf.2 (atom_triv ha), hf.2⟩
  have := Finset.card_le_card hsub
  omega

theorem N_le_M {m : ℕ} (S : Finset (BF m)) : N S ≤ M S :=
  le_trans (Nat.le_add_right _ _) (N_add_negLit_le_M S)

/-! ### NAND circuits give NAND-closed families -/

theorem nsl_gateSet {n g : ℕ} (p : Program nandSig n g) : NSL (gateSet p nandI) := by
  induction p with
  | empty => simpa [gateSet] using (NSL.empty (m := n))
  | @gate g p line ih =>
    rw [gateSet_gate]
    let u : BF n := p.wireFunction nandI (line.wires ⟨0, by show 0 < 2; omega⟩)
    let v : BF n := p.wireFunction nandI (line.wires ⟨1, by show 1 < 2; omega⟩)
    have e : (p.gate line).gateFunction nandI (Fin.last g) = nd u v := by
      rw [Program.gateFunction_gate_last]
      funext x
      unfold Line.eval
      simp only [nandI, nd, u, v]
      rfl
    rw [e]
    exact NSL.step u v ih (isWire_wireFunction p nandI _) (isWire_wireFunction p nandI _)

/-- Every straight-line family in the NAND basis containing the sorter outputs has at least `B`
non-constant, non-projection members. -/
def NandFamBound (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → NSL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ M S

/-- A NAND family bound is a NAND circuit bound. -/
theorem size_of_nandFamBound {n w B : ℕ} (h : NandFamBound n w B)
    (C : Circuit nandSig (n * w) (n * w)) (hC : Sorts nandI C) : B ≤ C.size := by
  have hb := h (gateSet C.program nandI) (C.eval nandI) hC (nsl_gateSet C.program)
    (fun p => isWire_wireFunction _ _ _)
  have hM : M (gateSet C.program nandI) ≤ (gateSet C.program nandI).card :=
    Finset.card_filter_le _ _
  have hc : (gateSet C.program nandI).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction nandI j))
  omega

/-- Every B2 family bound is a NAND family bound (class count ≤ function count). -/
theorem nandFamBound_of_sortFamBound {n w B : ℕ} (h : SortFamBound n w B) :
    NandFamBound n w B := fun S F hF hS hW =>
  (h S F hF hS.sl hW).trans (N_le_M S)

/-- The family bound with negated projections counted separately: classes plus negated
projection members. Implies `NandFamBound`. -/
def NandFamBoundNL (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → NSL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ N S + NegLit S

theorem nandFamBound_of_NL {n w B : ℕ} (h : NandFamBoundNL n w B) : NandFamBound n w B :=
  fun S F hF hS hW => (h S F hF hS hW).trans (N_add_negLit_le_M S)

/-! ### Conditional separation from a per-key gain of `6 * w` functions -/

/-- OPEN (hypothesis, not proved): fixing a key of a sorter family kills `6 * w` functions in the
NAND basis. B2 proves only `2 * w` classes (`sortFamBound_succ`). -/
def NandKeyStep6 : Prop :=
  ∀ n w B : ℕ, 3 ≤ n → 3 ≤ w → NandFamBound n w B → NandFamBound (n + 1) w (B + 6 * w)

/-- Base: three keys of `w ≥ 3` bits need `7w - 1` functions (transferred from B2). -/
theorem nandFamBound_three {w : ℕ} (hw : 3 ≤ w) : NandFamBound 3 w (7 * w - 1) :=
  nandFamBound_of_sortFamBound (sortFamBound_three_seven hw)

theorem nandFamBound_iter (h : NandKeyStep6) {w : ℕ} (hw : 3 ≤ w) :
    ∀ k : ℕ, NandFamBound (3 + k) w (7 * w - 1 + k * (6 * w)) := by
  intro k
  induction k with
  | zero => simpa using nandFamBound_three hw
  | succ k ih =>
    have := h (3 + k) w _ (by omega) hw ih
    rw [show 3 + (k + 1) = 3 + k + 1 by omega,
      show 7 * w - 1 + (k + 1) * (6 * w) = 7 * w - 1 + k * (6 * w) + 6 * w by ring]
    exact this

/-- **Conditional** (on the open `NandKeyStep6`): NAND strict separation for `n ≥ 6`, `w ≥ 3`. -/
theorem strictSeparationNand_of_keyStep6 (h : NandKeyStep6) {n w : ℕ} (hn : 6 ≤ n) (hw : 3 ≤ w) :
    StrictSeparationNand n w := by
  obtain ⟨K, hK, hs⟩ := exists_checker_nand (n := n) (w := w) (by omega) (by omega)
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = 3 + v := ⟨w - 3, by omega⟩
  have hb := size_of_nandFamBound (nandFamBound_iter h hw m) S hS
  have e1 : 3 + m - 1 = m + 2 := by omega
  have e2 : 3 + m - 2 = m + 1 := by omega
  have e3 : 5 * (3 + v) - 3 = 5 * v + 12 := by omega
  have e4 : 7 * (3 + v) - 1 = 7 * v + 20 := by omega
  rw [e1, e2, e3] at hs
  rw [e4] at hb
  have hm : 3 ≤ m := by omega
  nlinarith [Nat.mul_le_mul hm (Nat.zero_le v)]

end SortVsCheck.Nand
