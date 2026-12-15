module

public import SortVsCheck.ComparatorU2

/-!
# The `4 w - 3` comparison bound over the XOR-free basis `U₂` (SIDE MODEL): reduction and open step

**Basis restriction.** Everything here is about `U₂` (all binary gates except XOR/XNOR,
`SortVsCheck.U2`), not `B₂`. The bound `3 w - 1` over `U₂` is `U2.checker_size_ge_u2`
(`ComparatorU2.lean`); this file does NOT improve it unconditionally.

## What is proved (no `sorry`)

* `CmpU2Step w` (**OPEN**, one precise Prop): every `U₂` straight-line family containing the
  `(w+1)`-bit comparator loses at least **4** classes under `a_top := c`, then `b_top := c`
  (same `c`), for some `c`.
* `cmpU2LowerOpen_of_step`: `(∀ w ≥ 2, CmpU2Step w)` gives `CmpU2LowerOpen`
  (`4 w - 3` classes), by induction from the base `w = 2` (`Chk22.five_N`).
* `checker_size_ge_u2_four_of_open`: `CmpU2LowerOpen` gives `4 w - 3 ≤ C.size` for
  `U₂`-circuits computing the `w`-bit comparator.
* `u2_step_split`: the exact residue of the step. For some `c`, `a_top := c` loses 2 classes
  (`u2_two_kill`) and then EITHER `b_top := c` loses 2 more (total 4, which is `CmpU2Step`),
  OR the restricted family has a single `b_top`-masking gate (`Mono`), OR its two-kill constant
  for `b_top` is the opposite `!c`. Only the last two configurations are open.

## Why the step is open

The `3 w - 1` argument gets `2 + 1`; the optimal circuit
`(¬a∧b) ∨ ((¬a∨b)∧R)` loses `3 + 1`, and the alternative `(¬a∧(b∨R)) ∨ (b∧R)` loses `2 + 2`.
A proof needs a case analysis relating the two top-bit variables, which the one-variable
invariant `u2_inv` does not give (in the `Mono` configuration `b_top := c` is never the
absorbing constant of the masking gate, because `f|_{b := c}` is the non-trivial `R`).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

namespace U2

open scoped Classical

open Mask

/-- Restrict `a_top := c`. -/
noncomputable abbrev restrA {w : ℕ} (c : Bool) (S : Finset (BF (2 * (w + 1)))) :
    Finset (BF (2 * (w + 1))) :=
  S.image (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c))

/-- Restrict `a_top := c`, then `b_top := c`. -/
noncomputable abbrev restrAB {w : ℕ} (c : Bool) (S : Finset (BF (2 * (w + 1)))) :
    Finset (BF (2 * (w + 1))) :=
  (restrA c S).image (precomp (upd (pos 1 0 : Fin (2 * (w + 1))) c))

/-- **OPEN (`U₂`, side model).** The `4`-class elimination step for the `(w+1)`-bit comparator:
for every `U₂` straight-line family `S ∋ Fn (w+1)` some `c` makes `a_top := c, b_top := c`
lose at least four classes. -/
def CmpU2Step (w : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * (w + 1))), SLU S → Fn (w + 1) ∈ S → ∃ c, N (restrAB c S) + 4 ≤ N S

/-- **OPEN (`U₂`, side model): `4 w - 3` classes for the `w`-bit comparator** (`w ≥ 2`). -/
def CmpU2LowerOpen : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * w)), SLU S → Fn w ∈ S → 4 * w - 3 ≤ N S

/-- The `4`-kill step for all `w ≥ 2` gives `4 w - 3` over `U₂`. -/
theorem cmpU2LowerOpen_of_step (h : ∀ w : ℕ, 2 ≤ w → CmpU2Step w) : CmpU2LowerOpen := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => intro S hS hF; simpa using Chk22.five_N hS.toSL hF
  | succ w hw ih =>
    intro S hS hF
    obtain ⟨c, h4⟩ := h w hw S hS hF
    have hS1 := slu_comp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (upd_atom _ _) hS
    have hS2 := slu_comp (upd (pos 1 0 : Fin (2 * (w + 1))) c) (upd_atom _ _) hS1
    have hS3 := slu_comp (embc c w) (embc_atom c w) hS2
    have h3 := N_cmp_le (embc c w) (embc_atom c w) (restrAB c S)
    have hm : Fn w ∈ (restrAB c S).image (precomp (embc c w)) := by
      rw [← Fn_restrict_two c w]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hF))
    have h5 : 4 * w - 3 ≤ N ((restrAB c S).image (precomp (embc c w))) := ih _ hS3 hm
    have h6 : 4 * w - 3 ≤ N (restrAB c S) := h5.trans h3
    have h7 : 4 * (w + 1) - 3 ≤ N S := by omega
    exact h7

/-- Conditional on `CmpU2LowerOpen`: a `U₂` circuit for the `w`-bit comparator has at least
`4 w - 3` gates (`w ≥ 2`). -/
theorem checker_size_ge_u2_four_of_open (hO : CmpU2LowerOpen) {σ : Signature.{0}}
    (I : Interpretation σ Bool) (hU : U2Basis I) {w : ℕ} (hw : 2 ≤ w) (C : Circuit σ (2 * w) 1)
    (hC : C.FanInAtMost 2) (h : ChecksSorted I C) : 4 * w - 3 ≤ C.size := by
  have hw' : Fn w = C.program.wireFunction I (C.outputs 0) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Fn, decide_eq_true_eq]
    exact (h x).symm
  have hmem : Fn w ∈ gateSet C.program I := by
    have := isWire_wireFunction C.program I (C.outputs 0)
    rw [← hw'] at this
    exact this.resolve_left fun ha => Fn_not_triv w (by omega) (atom_triv ha)
  have hb := hO w hw _ (slu_gateSet C.program I hC hU) hmem
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

/-- **The residue of the `4`-kill step.** For some `c`: `a_top := c` loses two classes, and then
either `b_top := c` loses two more (`CmpU2Step` for this `S`), or the restricted family has a
single `b_top`-masking gate, or its `b_top` two-kill constant is `!c`. -/
theorem u2_step_split {w : ℕ} (hw : 1 ≤ w) {S : Finset (BF (2 * (w + 1)))} (hS : SLU S)
    (hF : Fn (w + 1) ∈ S) :
    ∃ c, N (restrA c S) + 2 ≤ N S ∧
      (N (restrAB c S) + 4 ≤ N S ∨ Mono (pos 1 0 : Fin (2 * (w + 1))) (restrA c S) ∨
        TwoKill (pos 1 0 : Fin (2 * (w + 1))) (!c) (restrA c S)) := by
  have hnt : ∀ c, ¬Triv (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1))) := by
    intro c hT
    have := triv_cmp (embc c w) (embc_atom c w) hT
    rw [Fn_restrict_one] at this
    exact Fn_not_triv w hw this
  obtain ⟨c, h1⟩ := u2_two_kill hS (pos 0 0) hF (Fn_not_triv (w + 1) (by omega))
    (Fn_dep_top w) hnt
  have hS1 : SLU (restrA c S) := slu_comp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (upd_atom _ _) hS
  have hf1 : precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1)) ∈ restrA c S :=
    Finset.mem_image_of_mem _ hF
  refine ⟨c, h1, ?_⟩
  rcases u2_inv (pos 1 0 : Fin (2 * (w + 1))) hS1 with hA | hB | ⟨c', hC⟩
  · exfalso
    rcases hA _ hf1 with h | h
    · exact hnt c h
    · exact Fn_dep_second c hw h
  · exact Or.inr (Or.inl hB)
  · by_cases hcc : c' = c
    · rw [hcc] at hC
      left
      have h2 : N (restrAB c S) + 2 ≤ N (restrA c S) := hC.drop
      have h1' : N (restrA c S) + 2 ≤ N S := h1
      omega
    · have : c' = !c := by cases c <;> cases c' <;> simp_all
      rw [this] at hC
      exact Or.inr (Or.inr hC)

end U2



#print axioms U2.cmpU2LowerOpen_of_step
#print axioms U2.checker_size_ge_u2_four_of_open
#print axioms U2.u2_step_split

end SortVsCheck
