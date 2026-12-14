module

public import SortVsCheck.Checker
public import SortVsCheck.Trivial
public import SortVsCheck.Threshold
public import SortVsCheck.Threshold52

/-!
# One-bit keys: sorting is strictly harder than checking

For `w = 1`, a sorter computes every threshold function of its `n` input bits, so it has at
least `2n - 2` gates (any fan-in-2 basis), while a `B₂` checker with `2n - 3` gates exists.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-- The number of ones of a one-bit-key input, counted key by key. -/
theorem weight_eq_card_keys {n : ℕ} (x : Fin (n * 1) → Bool) :
    weight x = (Finset.univ.filter fun t : Fin n => x (pos t 0) = true).card := by
  rw [weight, ← Finset.card_image_of_injective _
    (fun (a b : Fin n) (h : pos a (0 : Fin 1) = pos b 0) => (pos_injective h).1)]
  congr 1
  ext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h; exact ⟨i, h, rfl⟩
  · rintro ⟨t, ht, he⟩
    rw [← (pos_injective he).1]; exact ht

/-- A sorter of one-bit keys outputs every threshold function: output `n - k` is
"at least `k` ones". -/
theorem Sorts.one_bit_thresholds {σ : Signature} {I : Interpretation σ Bool} {n : ℕ}
    {C : Circuit σ (n * 1) (n * 1)} (h : Sorts I C) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n * 1) :
    ∃ o : Fin (n * 1), ∀ x, C.eval I x o = decide (k ≤ weight x) := by
  refine ⟨pos ⟨n - k, by omega⟩ 0, fun x => ?_⟩
  have hx : x = ofKeys fun t _ => x (pos t 0) := by
    refine ext_of_key fun i => ?_
    rw [key_ofKeys]
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have hs := sorted_const_keys (fun t => x (pos t 0)) (hx ▸ (h x).1) (h x).2 ⟨n - k, by omega⟩ 0
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun t => x (pos t 0) = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hsum
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hs, weight_eq_card_keys]
  simp only
  omega

/-- **Sorting one-bit keys needs `2n - 2` gates** over any fan-in-2 basis. -/
theorem one_bit_sorting_lower_bound_of_fanIn {σ : Signature} (I : Interpretation σ Bool) {n : ℕ}
    (C : Circuit σ (n * 1) (n * 1)) (hC : C.FanInAtMost 2) (h : Sorts I C) :
    2 * n - 2 ≤ C.size := by
  simpa using thresholds_size_ge_of_fanIn I C hC fun k h1 hk => h.one_bit_thresholds k h1 hk

/-- **Sorting one-bit keys needs `2n - 2` gates** in `B₂`. -/
theorem one_bit_sorting_lower_bound {n : ℕ} (C : Circuit (fullSignature 2 Bool) (n * 1) (n * 1))
    (h : Sorts B2 C) : 2 * n - 2 ≤ C.size := by
  simpa using thresholds_size_ge C fun k h1 hk => h.one_bit_thresholds k h1 hk

/-- **Strict separation for one-bit keys.** For every `n ≥ 2` there is a `B₂` checker with at
most `2n - 3` gates, and every `B₂` sorter has at least `2n - 2` gates. -/
theorem one_bit_sorting_harder_than_checking (n : ℕ) (hn : 2 ≤ n) :
    (∃ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 2 * n - 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (n * 1) (n * 1), Sorts B2 C → 2 * n - 2 ≤ C.size) := by
  refine ⟨?_, fun C h => one_bit_sorting_lower_bound C h⟩
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (w := 1) hn le_rfl
  exact ⟨C, hC, hs.trans (by omega)⟩

/-- **Sorting one-bit keys needs `3n - 4` gates** over any fan-in-2 basis. -/
theorem one_bit_sorting_lower_bound3_of_fanIn {σ : Signature} (I : Interpretation σ Bool) {n : ℕ}
    (C : Circuit σ (n * 1) (n * 1)) (hC : C.FanInAtMost 2) (h : Sorts I C) :
    3 * n - 4 ≤ C.size := by
  simpa using thresholds_size_ge3_of_fanIn I C hC fun k h1 hk => h.one_bit_thresholds k h1 hk

/-- **Sorting one-bit keys needs `3n - 4` gates** in `B₂`. -/
theorem one_bit_sorting_lower_bound3 {n : ℕ} (C : Circuit (fullSignature 2 Bool) (n * 1) (n * 1))
    (h : Sorts B2 C) : 3 * n - 4 ≤ C.size := by
  simpa using thresholds_size_ge3 C fun k h1 hk => h.one_bit_thresholds k h1 hk

end SortVsCheck
