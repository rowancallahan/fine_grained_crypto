module

public import SortVsCheck.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# Average-case sorting (definition only)

`Sorts` asks for correctness on every input. The average-case version asks for correctness on
all but an `ε` fraction of uniformly random inputs. A circuit that "guesses" one rearrangement
is correct on a small fraction of inputs; this definition is what rules it out by a size bound
plus an `ε`, instead of by fiat.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-- `C` sorts the single input `x`. -/
def SortsAt {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) (x : Fin (n * w) → Bool) : Prop :=
  Rearrangement x (C.eval I x) ∧ SortedKeys (C.eval I x)

instance {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) (x : Fin (n * w) → Bool) : Decidable (SortsAt I C x) := by
  unfold SortsAt; infer_instance

/-- `C` sorts all but an `ε` fraction of the `2 ^ (n * w)` inputs. -/
def SortsExceptFraction {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) (ε : ℚ) : Prop :=
  (1 - ε) * 2 ^ (n * w) ≤ ((Finset.univ.filter fun x => SortsAt I C x).card : ℚ)

/-- Worst-case sorting is the case `ε = 0`. -/
theorem sorts_iff_sortsExceptFraction_zero {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) : Sorts I C ↔ SortsExceptFraction I C 0 := by
  have hcard : (Finset.univ : Finset (Fin (n * w) → Bool)).card = 2 ^ (n * w) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold SortsExceptFraction
  rw [sub_zero, one_mul]
  constructor
  · intro h
    have : (Finset.univ.filter fun x => SortsAt I C x) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact h x
    rw [this, hcard]; push_cast; exact le_rfl
  · intro h x
    have hle : 2 ^ (n * w) ≤ (Finset.univ.filter fun x => SortsAt I C x).card := by exact_mod_cast h
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hcard ▸ hle)
    have hx : x ∈ Finset.univ.filter fun x => SortsAt I C x := by rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2

end SortVsCheck
