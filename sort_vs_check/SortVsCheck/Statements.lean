module

public import SortVsCheck.Checker
public import SortVsCheck.Trivial
public import SortVsCheck.OneBit

/-!
# The statements

Circuit model: CSLib circuits over the full binary basis `B₂` (any 2-input gate, cost 1 each;
see `SortVsCheck.Defs`). Lower bounds over `B₂` hold over every fan-in-2 basis.

* Statement 3 (proved): `checker_upper_bound`.
* Statement 4 (proved): `sorting_trivial_lower_bound`.
* Statement 5 (OPEN, `sorry`): `sorting_lower_bound_target`, and the variant
  `sorting_lower_bound_target_wide` for `w ≥ 2 log₂ n`.
* Statement 6 (OPEN, `sorry`): `sorting_checking_constant_gap`.
* Statement 6 restricted to `w = 1` (proved): `sorting_checking_gap_one_bit_exact`
  (`2n - 3` against `3n - 4`) and `sorting_checking_constant_gap_one_bit`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-- **Statement 3 (checker upper bound).** For `n ≥ 1` keys of `w ≥ 1` bits there is a `B₂`
circuit of size at most `4 * n * w` that checks sortedness. -/
theorem checker_upper_bound :
    ∃ c₁ : ℕ, ∀ n w : ℕ, 1 ≤ n → 1 ≤ w →
      ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧ C.size ≤ c₁ * n * w :=
  ⟨4, fun _ _ hn hw => exists_checker_B2_linear hn hw⟩

/-- **Statement 4 (trivial sorting lower bound).** Every circuit, over any basis whatsoever,
that sorts `n ≥ 2` keys of `w` bits has at least `n * w` gates. -/
theorem sorting_trivial_lower_bound {σ : Signature} (I : Interpretation σ Bool) (n w : ℕ)
    (hn : 2 ≤ n) (C : Circuit σ (n * w) (n * w)) (h : Sorts I C) : n * w ≤ C.size :=
  h.size_ge hn

/-- **Statement 5 (target, OPEN).** Sorting `n` keys of `w ≥ log₂ n` bits needs
`Ω(w * n * log n)` gates: for some constant `c`, `n * w * ⌊log₂ n⌋ ≤ c * size`.

Not proved. Farhadi, Hajiaghayi, Larsen and Shi (STOC 2019) derive it from the Li–Li network
coding conjecture. Unconditionally it would be a superlinear circuit lower bound for an explicit
function. The restriction `log₂ n ≤ w` is needed: Asharov, Lin and Shi give sorting circuits
below `n log n` size for short keys. -/
theorem sorting_lower_bound_target :
    ∃ c : ℕ, 0 < c ∧ ∀ n w : ℕ, Nat.log2 n ≤ w →
      ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
        n * w * Nat.log2 n ≤ c * C.size := by
  sorry

/-- **Statement 5, wide-key variant (OPEN).** Same as statement 5 but only for `w ≥ 2 log₂ n`.
This is the regime the conditional result supports: its bound has the shape
`n * (w - log n) * log n`, which says nothing at `w = log n` exactly. Implied by
`sorting_lower_bound_target`. -/
theorem sorting_lower_bound_target_wide :
    ∃ c : ℕ, 0 < c ∧ ∀ n w : ℕ, 2 * Nat.log2 n ≤ w →
      ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
        n * w * Nat.log2 n ≤ c * C.size := by
  sorry

/-- **Statement 6 (weaker target, OPEN).** A constant-factor gap: for all large enough `n` and
all `w ≥ 1`, checking needs at most `(b/d) * n * w` gates and sorting needs at least
`(a/d) * n * w` gates, with `a > b`.

Not proved. The checker above gives `b/d = 4`, so this needs a sorting lower bound above
`4 * n * w`, beyond the best known bounds for explicit functions in this model (about `3.1 N`
gates on `N` inputs). -/
theorem sorting_checking_constant_gap :
    ∃ a b d n₀ : ℕ, b < a ∧ ∀ n w : ℕ, n₀ ≤ n → 1 ≤ w →
      (∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧ d * C.size ≤ b * n * w) ∧
      (∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C → a * n * w ≤ d * C.size) := by
  sorry

/-- **Statement 6, weakened (proved).** Changes from statement 6: one-bit keys only (`w = 1`),
and the gap is additive (`2n - 2` against `2n - 3`), not a constant factor. It holds for every
`n ≥ 2`: the smallest sorter is strictly larger than the smallest checker. -/
theorem sorting_harder_than_checking_one_bit (n : ℕ) (hn : 2 ≤ n) :
    (∃ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 2 * n - 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (n * 1) (n * 1), Sorts B2 C → 2 * n - 2 ≤ C.size) :=
  one_bit_sorting_harder_than_checking n hn

/-- **Statement 6 for one-bit keys (proved).** Change from statement 6: `w = 1` only.
Checking takes at most `2n - 3` gates and sorting at least `3n - 4`. -/
theorem sorting_checking_gap_one_bit_exact (n : ℕ) (hn : 2 ≤ n) :
    (∃ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 2 * n - 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (n * 1) (n * 1), Sorts B2 C → 3 * n - 4 ≤ C.size) :=
  ⟨(one_bit_sorting_harder_than_checking n hn).1, fun C h => one_bit_sorting_lower_bound3 C h⟩

/-- **Statement 6 for one-bit keys, in the constant-factor form (proved).** With `w = 1`:
for all `n ≥ 8`, checking takes at most `2 * n` gates and sorting at least `(5/2) * n`. -/
theorem sorting_checking_constant_gap_one_bit :
    ∃ a b d n₀ : ℕ, b < a ∧ ∀ n : ℕ, n₀ ≤ n →
      (∃ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C ∧ d * C.size ≤ b * n) ∧
      (∀ C : Circuit (fullSignature 2 Bool) (n * 1) (n * 1), Sorts B2 C → a * n ≤ d * C.size) := by
  refine ⟨5, 4, 2, 8, by decide, fun n hn => ?_⟩
  obtain ⟨⟨C, hC, hs⟩, hlow⟩ := sorting_checking_gap_one_bit_exact n (by omega)
  exact ⟨⟨C, hC, by omega⟩, fun C' h' => by have := hlow C' h'; omega⟩

end SortVsCheck
