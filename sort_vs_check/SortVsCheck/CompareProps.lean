module

public import SortVsCheck.Margins
public import SortVsCheck.Tiny.Check22

/-!
# Comparison of two keys, and a conditional route to `StrictSeparation 3 w`

* `LE w x`: `[a ≤ b]` for the two `w`-bit keys of `x` (key 0 = `a`, key 1 = `b`, most significant
  bit first, the repo's encoding).  `ChecksSorted B2 C` for `n = 2` is exactly "`C` computes `LE w`"
  (`checksSorted_two_iff`), so `TwoKeyCheckerTarget w` is the statement "every `B₂` circuit for
  `LE w` has `≥ 4w - 3` gates".
* `CmpLowerOpen c` (**OPEN** as a family, for any `c` beyond what is proved): every `B₂` circuit
  computing `LE w` has `≥ c w` gates.
  Proved instances: `c w = 2w - 1` (`cmpLowerOpen_two_mul_sub_one`), and `c w = 4w - 3` at
  `w = 1, 2` (`cmpLowerAt_four_one`, `cmpLowerAt_four_two`).  Upper bound `4w - 3`
  (`cmp_upper`).  Exact values at `w = 1, 2` are `1, 5`; `w = 3`: a SAT search (sizes 7, 8, 9) did not finish within 2 minutes, so it is unknown; see the
  report (not a Lean theorem).
* `NoShare3Open K` (**OPEN**): for every `L` that lower-bounds comparison, every `B₂` sorter of
  three `w`-bit keys has `≥ 3 L - K` gates ("no sharing between the three comparisons").
* `strictSeparation_three_of_cmp_noShare` (CONDITIONAL): `CmpLowerOpen c`, `NoShare3Open K` and
  `8w - 4 + K ≤ 3 c w` give `StrictSeparation 3 w`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- `[a ≤ b]` for the two `w`-bit keys of `x`. -/
def LE (w : ℕ) (x : Fin (2 * w) → Bool) : Bool :=
  decide (val (key x (0 : Fin 2)) ≤ val (key x (1 : Fin 2)))

/-- `C` computes `LE w`. -/
def ComputesLE (w : ℕ) (C : Circuit (fullSignature 2 Bool) (2 * w) 1) : Prop :=
  ∀ x, C.eval B2 x 0 = LE w x

theorem sortedKeys_two_iff {w : ℕ} (x : Fin (2 * w) → Bool) :
    SortedKeys x ↔ val (key x (0 : Fin 2)) ≤ val (key x (1 : Fin 2)) := by
  constructor
  · intro h; exact h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h
    · exact absurd hij (by decide)
    · exact le_rfl

theorem checksSorted_two_iff {w : ℕ} (C : Circuit (fullSignature 2 Bool) (2 * w) 1) :
    ChecksSorted B2 C ↔ ComputesLE w C := by
  unfold ChecksSorted ComputesLE LE
  constructor
  · intro h x
    have := h x
    rw [sortedKeys_two_iff] at this
    cases hc : C.eval B2 x 0 <;> simp_all
  · intro h x
    rw [h x, sortedKeys_two_iff]; simp

/-- **OPEN (for non-proved `c`).** Every `B₂` circuit computing `LE w` has at least `c w` gates. -/
def CmpLowerOpen (c : ℕ → ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (2 * w) 1), ComputesLE w C → c w ≤ C.size

/-- Upper bound: `LE w` has a `B₂` circuit with at most `4w - 3` gates (`w ≥ 1`). -/
theorem cmp_upper {w : ℕ} (hw : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C ∧ C.size ≤ 4 * w - 3 := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := 2) (w := w) le_rfl hw
  exact ⟨C, (checksSorted_two_iff C).1 hC, by simpa using hs⟩

/-- Proved: the essential-variable bound `2w - 1`. -/
theorem cmpLowerOpen_two_mul_sub_one : CmpLowerOpen (fun w => 2 * w - 1) :=
  fun _ C h => two_key_checker_size_ge C ((checksSorted_two_iff C).2 h)

/-- `4w - 3` is the lower bound `CmpLowerOpen` for all `w` iff `TwoKeyCheckerTarget` holds for all `w`. -/
theorem cmpLowerOpen_four_iff :
    CmpLowerOpen (fun w => 4 * w - 3) ↔ ∀ w, TwoKeyCheckerTarget w :=
  ⟨fun h w C hC => h w C ((checksSorted_two_iff C).1 hC),
   fun h w C hC => h w C ((checksSorted_two_iff C).2 hC)⟩

/-- Proved: `4w - 3` at `w = 1` (exact value 1). -/
theorem cmpLowerAt_four_one (C : Circuit (fullSignature 2 Bool) (2 * 1) 1) (h : ComputesLE 1 C) :
    4 * 1 - 3 ≤ C.size := twoKeyCheckerTarget_one C ((checksSorted_two_iff C).2 h)

/-- Proved: `4w - 3` at `w = 2` (exact value 5). -/
theorem cmpLowerAt_four_two (C : Circuit (fullSignature 2 Bool) (2 * 2) 1) (h : ComputesLE 2 C) :
    4 * 2 - 3 ≤ C.size := twoKeyCheckerTarget_two C ((checksSorted_two_iff C).2 h)

/-- **OPEN (B).** "No sharing among the three comparisons of a 3-key sorter": for every `L`
lower-bounding `B₂` comparison at width `w`, every `B₂` sorter of three `w`-bit keys has at
least `3 L - K` gates. -/
def NoShare3Open (K : ℕ) : Prop :=
  ∀ (w L : ℕ), 1 ≤ w → (∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C → L ≤ C.size) →
    ∀ S : Circuit (fullSignature 2 Bool) (3 * w) (3 * w), Sorts B2 S → 3 * L - K ≤ S.size

/-- **Conditional (C).** `CmpLowerOpen c`, `NoShare3Open K` and the arithmetic condition
`8w - 4 + K ≤ 3 c(w)` give `StrictSeparation 3 w` (checker size `8w - 5`). -/
theorem strictSeparation_three_of_cmp_noShare {c : ℕ → ℕ} {K w : ℕ} (hc : CmpLowerOpen c)
    (hn : NoShare3Open K) (hw : 1 ≤ w) (ha : 8 * w - 4 + K ≤ 3 * c w) :
    StrictSeparation 3 w := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := 3) (w := w) (by omega) hw
  refine ⟨C, hC, fun S hS => ?_⟩
  have := hn w (c w) hw (fun C' h' => hc w C' h') S hS
  have h2 : (3 - 1) * (4 * w - 3) + (3 - 2) = 8 * w - 5 := by omega
  omega

/-- With `c w = 4w - 3` (the conjectured exact value) the arithmetic holds for `K = 0` from
`w ≥ 2`, and for `K ≤ 4w - 5` in general. -/
theorem arith_four (K w : ℕ) (hw : 1 ≤ w) (hK : K + 5 ≤ 4 * w) :
    8 * w - 4 + K ≤ 3 * (4 * w - 3) := by omega

/-- With `c w = 3w - 1` (the bound proved only over `U₂`, not `B₂`) the arithmetic needs `K ≤ w + 1`. -/
theorem arith_three (K w : ℕ) (hw : 1 ≤ w) (hK : K ≤ w + 1) :
    8 * w - 4 + K ≤ 3 * (3 * w - 1) := by omega

/-- Minimal slope: with `K = 0` it suffices that `3 c(w) ≥ 8w - 4`, i.e. `c(w) ≥ ⌈(8w-4)/3⌉`.
The proved `2w - 1` does **not** suffice (`3(2w-1) = 6w - 3 < 8w - 4` for `w ≥ 1`). -/
theorem trivial_cmp_insufficient (w : ℕ) (hw : 1 ≤ w) : 3 * (2 * w - 1) < 8 * w - 4 + 0 := by
  omega

/-- Corollary: the full conditional statement for `c w = 4w - 3` and `K = 0`, `w ≥ 2`. -/
theorem strictSeparation_three_of_four_noShare (hc : CmpLowerOpen (fun w => 4 * w - 3))
    (hn : NoShare3Open 0) {w : ℕ} (hw : 2 ≤ w) : StrictSeparation 3 w :=
  strictSeparation_three_of_cmp_noShare hc hn (by omega) (arith_four 0 w (by omega) (by omega))

#print axioms checksSorted_two_iff
#print axioms cmp_upper
#print axioms cmpLowerOpen_two_mul_sub_one
#print axioms cmpLowerOpen_four_iff
#print axioms cmpLowerAt_four_two
#print axioms strictSeparation_three_of_cmp_noShare
#print axioms strictSeparation_three_of_four_noShare

end SortVsCheck
