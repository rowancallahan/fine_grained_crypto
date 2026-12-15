module

public import SortVsCheck.Margins

/-!
# Parts: "a sorter contains a checker plus r more gates" (conditional)

`SortGeCheckPlus r n w`: every `B₂` sorter of `n` keys of `w` bits is at least `r` gates larger than
SOME checker. This is the relative form of "no gate does comparison and routing at once": it needs no
absolute lower bound on checkers.

What follows (proved below, standard axioms):
* `minChecker`: a checker of minimum size exists; it is at most `4nw` gates (`exists_checker_B2_linear`).
* `strictSeparation_of_parts`: `SortGeCheckPlus r n w` with `r ≥ 1` gives `StrictSeparation n w`.
* `ratio_of_parts`: `SortGeCheckPlus r n w` gives ONE checker `K` (the minimal one) with
  `(4nw + r) · |K| ≤ 4nw · |S|` for every sorter `S`, i.e. `|S| / |K| ≥ 1 + r / (4nw)`.
  With `r = c·n·w` this is ratio `≥ 1 + c/4` against the minimal checker. It says nothing against the
  constructed checker (size `(n−1)(4w−3)+(n−2)`), whose ratio to the minimal one is unknown.
-/

@[expose] public section

namespace SortVsCheck
namespace Parts

open Cslib.Circuits

/-- **Open (statement only).** Every sorter is at least `r` gates larger than some checker. -/
def SortGeCheckPlus (r n w : ℕ) : Prop :=
  ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧ C.size + r ≤ S.size

theorem exists_checker_le {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) :
    ∃ s, ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧ C.size = s := by
  obtain ⟨C, hC, -⟩ := exists_checker_B2_linear hn hw
  exact ⟨_, C, hC, rfl⟩

open Classical in
/-- A checker of minimum size. -/
theorem minChecker {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧ K.size ≤ 4 * n * w ∧
      ∀ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C → K.size ≤ C.size := by
  have hex := exists_checker_le hn hw
  obtain ⟨K, hK, hKs⟩ := Nat.find_spec hex
  refine ⟨K, hK, ?_, fun C hC => hKs ▸ Nat.find_min' hex ⟨C, hC, rfl⟩⟩
  obtain ⟨C, hC, hCs⟩ := exists_checker_B2_linear hn hw
  exact (hKs ▸ Nat.find_min' hex ⟨C, hC, rfl⟩).trans hCs

/-- `r ≥ 1` extra gates over some checker, for every sorter, is strict separation. -/
theorem strictSeparation_of_parts {r n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (hr : 1 ≤ r)
    (h : SortGeCheckPlus r n w) : StrictSeparation n w := by
  obtain ⟨K, hK, -, hmin⟩ := minChecker hn hw
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨C, hC, hle⟩ := h S hS
  have := hmin C hC
  omega

/-- **Ratio against the minimal checker.** `|S| / |K| ≥ 1 + r / (4nw)` for one checker `K` and
every sorter `S`. -/
theorem ratio_of_parts {r n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (h : SortGeCheckPlus r n w) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        (4 * n * w + r) * K.size ≤ 4 * n * w * S.size := by
  obtain ⟨K, hK, hKle, hmin⟩ := minChecker hn hw
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨C, hC, hle⟩ := h S hS
  have h1 : K.size + r ≤ S.size := (Nat.add_le_add_right (hmin C hC) r).trans hle
  calc (4 * n * w + r) * K.size = 4 * n * w * K.size + r * K.size := by ring
    _ ≤ 4 * n * w * K.size + r * (4 * n * w) := Nat.add_le_add_left (Nat.mul_le_mul_left r hKle) _
    _ = 4 * n * w * (K.size + r) := by ring
    _ ≤ 4 * n * w * S.size := Nat.mul_le_mul_left _ h1

end Parts
end SortVsCheck
