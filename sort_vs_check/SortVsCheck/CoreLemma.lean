module

public import SortVsCheck.TwoCmpNoShare
public import SortVsCheck.KeyZeroSep

/-!
# The core lemma as one named Prop: chain additivity

See `CORE_LEMMA.md` and `data/core/STATUS_core_lemma.md`.

`ChainAdditive R c`: for the job `R w` (a property of circuits on `k` keys of width `w`), every
circuit for width `w + 1` costs at least `c` more than some circuit for width `w`. For a bit-serial
chain whose level gadget costs `c` with free state, this is "levels cannot share".
It is an OPEN `Prop`, never assumed.

Proved implications:
* `twoKeyCheckerTarget_of_CA`: CA for comparison with `c = 4` (the gadget `MAJ(¬a, b, t)` costs 4)
  gives `TwoKeyCheckerTarget w` (`4w - 3`) for every `w`;
* `twoCmpStrong_of_CA`: CA for the pair `{[a≤b],[b≤c]}` with `c = 8` gives `TwoCmpNoShareStrongOpen 0`;
* `strictSeparation_of_CA_sort`: CA for three-key sorting with `c = 8` gives `StrictSeparation 3 w` at
  every `w ≥ 1` directly (circuit sizes; it does not give the family-level `MuxLowerOpen`).

Refuted instance: `not_CA_check`, CA for the three-key checker with `c = 8` is false
(`CHECK(3,1) = 3`, `CHECK(3,2) ≤ 9`).
-/

@[expose] public section

namespace SortVsCheck
namespace JobCosts
open Cslib.Circuits

/-- **OPEN (core lemma, one Prop).** Each extra bit level of the job `R` costs at least `c` gates. -/
def ChainAdditive {k : ℕ} {o : ℕ → ℕ}
    (R : (w : ℕ) → Circuit (fullSignature 2 Bool) (k * w) (o w) → Prop) (c : ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (k * (w + 1)) (o (w + 1))), R (w + 1) C →
    ∃ C' : Circuit (fullSignature 2 Bool) (k * w) (o w), R w C' ∧ C'.size + c ≤ C.size

/-- Iterating chain additivity from a base bound at width `1`. -/
theorem chain_bound {k c b : ℕ} {o : ℕ → ℕ}
    {R : (w : ℕ) → Circuit (fullSignature 2 Bool) (k * w) (o w) → Prop}
    (H : ChainAdditive R c) (hb : ∀ C, R 1 C → b ≤ C.size) :
    ∀ w (C : Circuit (fullSignature 2 Bool) (k * (w + 1)) (o (w + 1))), R (w + 1) C →
      b + c * w ≤ C.size := by
  intro w
  induction w with
  | zero => intro C hC; simpa using hb C hC
  | succ w ih =>
    intro C hC
    obtain ⟨C', hC', hs⟩ := H (w + 1) C hC
    have := ih C' hC'
    rw [Nat.mul_succ]; omega

/-! ### Instances -/

/-- One comparison `[a ≤ b]`. -/
def CmpJob (w : ℕ) (C : Circuit (fullSignature 2 Bool) (2 * w) 1) : Prop := ComputesLE w C

/-- The pair `{[a ≤ b], [b ≤ c]}`. -/
def PairJob (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) 2) : Prop := ComputesTwoCmp w C

/-- Sorting three keys. -/
def SortJob (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) : Prop := Sorts B2 C

/-- Checking three keys. -/
def CheckJob (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) 1) : Prop := ChecksSorted B2 C

/-- **CA(comparison, 4) → `TwoKeyCheckerTarget`** at every width. -/
theorem twoKeyCheckerTarget_of_CA (H : ChainAdditive (o := fun _ => 1) CmpJob 4) : ∀ w, TwoKeyCheckerTarget w := by
  rw [← cmpLowerOpen_four_iff]
  intro w C hC
  rcases w with _ | w
  · simp
  · have := chain_bound H (fun C hC => cmpLowerAt_four_one C hC) w C hC
    show 4 * (w + 1) - 3 ≤ C.size
    omega

/-- At width `1` the two outputs `¬a ∨ b` and `¬b ∨ c` are distinct and not inputs: two gates. -/
theorem pair_one_ge_two (C : Circuit (fullSignature 2 Bool) (3 * 1) 2) (hC : ComputesTwoCmp 1 C) :
    2 ≤ C.size := by
  have ev : ∀ x o, C.eval B2 x o = C.program.trace B2 x (C.outputs o) := fun _ _ => rfl
  -- neither output is an input wire
  have notin : ∀ (o : Fin 2) (i : Fin (3 * 1)), C.outputs o ≠ .input i := by
    intro o i h
    have hx : ∀ x : Fin (3 * 1) → Bool, C.eval B2 x o = x i := fun x => by
      rw [ev, h, Program.trace_input]
    have n0 : ∀ i : Fin (3 * 1), ¬ ∀ x : Fin (3 * 1) → Bool, LE3 1 0 1 x = x i := by decide
    have n1 : ∀ i : Fin (3 * 1), ¬ ∀ x : Fin (3 * 1) → Bool, LE3 1 1 2 x = x i := by decide
    fin_cases o
    · exact n0 i fun x => ((hC x).1).symm.trans (hx x)
    · exact n1 i fun x => ((hC x).2).symm.trans (hx x)
  have hdiff : C.outputs 0 ≠ C.outputs 1 := by
    intro h
    have : ∀ x : Fin (3 * 1) → Bool, LE3 1 0 1 x = LE3 1 1 2 x := fun x => by
      rw [← (hC x).1, ← (hC x).2, ev, ev, h]
    have n2 : ¬ ∀ x : Fin (3 * 1) → Bool, LE3 1 0 1 x = LE3 1 1 2 x := by decide
    exact n2 this
  obtain ⟨g0, hg0⟩ : ∃ g, C.outputs 0 = .gate g := by
    cases h : C.outputs 0 with
    | input i => exact absurd h (notin 0 i)
    | gate g => exact ⟨g, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g, C.outputs 1 = .gate g := by
    cases h : C.outputs 1 with
    | input i => exact absurd h (notin 1 i)
    | gate g => exact ⟨g, rfl⟩
  have hne : g0 ≠ g1 := fun e => hdiff (by rw [hg0, hg1, e])
  have := Finset.card_le_univ ({g0, g1} : Finset (Fin C.size))
  rw [Finset.card_pair hne, Fintype.card_fin] at this
  exact this

/-- **CA(pair, 8) → `TwoCmpNoShareStrongOpen 0`**: the pair costs `2 (4w - 3) = 8w - 6`. -/
theorem twoCmpStrong_of_CA (H : ChainAdditive (o := fun _ => 2) PairJob 8) : TwoCmpNoShareStrongOpen 0 := by
  intro w C hC
  rcases w with _ | w
  · simp
  · have := chain_bound H (fun C hC => pair_one_ge_two C hC) w C hC
    omega

/-- **CA(three-key sorting, 8) → strict separation at every width `≥ 1`** (checker `8w - 5`,
sorter `≥ 6 + 8 (w - 1) = 8w - 2`). -/
theorem strictSeparation_of_CA_sort (H : ChainAdditive (o := fun w => 3 * w) SortJob 8) :
    ∀ w, 1 ≤ w → StrictSeparation 3 w := by
  intro w hw
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := 3) (w := v + 1) (by omega) (by omega)
  refine ⟨K, hK, fun S hS => ?_⟩
  have hb : ∀ C, SortJob 1 C → 6 ≤ C.size := fun C hC =>
    size_of_sortFamBound (sortFamBound_general (n := 3) (by omega) 1 (by omega)) C hC
  have := chain_bound H hb v S hS
  have : (3 - 1) * (4 * (v + 1) - 3) + (3 - 2) = 8 * v + 3 := by omega
  omega

/-- **CA(three-key checker, 8) is FALSE**: `CHECK(3,1) ≥ 3` but `CHECK(3,2) ≤ 9 < 3 + 8`. -/
theorem not_CA_check : ¬ ChainAdditive (o := fun _ => 1) CheckJob 8 := by
  intro H
  obtain ⟨K, hK, hs⟩ := job3_upper_two
  obtain ⟨K', hK', hs'⟩ := H 1 K hK
  have := job3_exact_one K' hK'
  omega

end JobCosts
end SortVsCheck
