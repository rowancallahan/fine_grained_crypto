module

public import SortVsCheck.Checker
public import SortVsCheck.BlockZero
public import SortVsCheck.Margins

/-!
# A cheaper checker for two-bit keys, and separation for every `n` at `w = 2`

Write key `i` as `(h i, l i)` (high bit, low bit) and let `t i = l i && !l (i+1)`.
Then `k i ≤ k (i+1)` iff the one-bit sequence `h i, h i ⊕ t i, h (i+1)` is sorted
(equivalently `h i, h (i+1) ⊕ t i, h (i+1)`). Since `t (i-1)` and `t i` are never both true
(`l i` would be both `0` and `1`), the middle key of a triple can be dropped:
`k (i-1) ≤ k i ≤ k (i+1)` iff `h (i-1), h i ⊕ t (i-1), h i ⊕ t i, h (i+1)` is sorted.
That costs 9 gates for two comparisons (`t`, `t`, two XORs, three implications, two ANDs)
instead of `5 + 5 + 1 = 11`.

Chaining blocks: `5 n - 6` gates for odd `n ≥ 3`, `5 n - 5` for even `n ≥ 2`
(`exists_checker_B2_two`). The sorter bound `5 n - 3` (`BlockZero.sorter_bound`, `n ≥ 3`) then
gives `StrictSeparation n 2` for all `n ≥ 2`, with margin `2` (even `n`) or `3` (odd `n`).
-/

@[expose] public section

namespace SortVsCheck
namespace CheckerTwo

open Cslib.Circuits

theorem val_two (b : Fin 2 → Bool) : val b = 2 * (b 0).toNat + (b 1).toNat := by
  simp [val]

/-- One `B₂` gate on two available functions, then continue with the enlarged set. -/
theorem gate_step {N k : ℕ} {s t : Set ((Fin N → Bool) → Bool)} {f g : (Fin N → Bool) → Bool}
    (op : Bool → Bool → Bool) (hf : f ∈ s) (hg : g ∈ s)
    (h : Synthesis B2 (s ∪ {fun x => op (f x) (g x)}) t k) : Synthesis B2 s t (1 + k) := by
  have h1 : Synthesis B2 s {fun x => op (f x) (g x)} 1 := by
    simpa using (Synthesis.of_mem hf).combine (Synthesis.of_mem hg) (b2_gate f g op)
  exact h1.trans h

/-- **Two adjacent comparisons of two-bit words in 9 gates.** -/
theorem block_synth {N : ℕ} (α β γ : Fin 2 → Fin N) {s : Set ((Fin N → Bool) → Bool)}
    (hin : inputs N ⊆ s) :
    Synthesis B2 s {(fun x => decide (val (x ∘ α) ≤ val (x ∘ β)) &&
      decide (val (x ∘ β) ≤ val (x ∘ γ)))} 9 := by
  have mem : ∀ i, (fun x : Fin N → Bool => x i) ∈ s := fun i => hin ⟨i, rfl⟩
  show Synthesis B2 s _ (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))
  -- t1 = a1 && !b1
  refine gate_step (fun p q => p && !q) (mem (α 1)) (mem (β 1)) ?_
  -- t2 = b1 && !c1
  refine gate_step (fun p q => p && !q) (Or.inl (mem (β 1))) (Or.inl (mem (γ 1))) ?_
  -- u = b0 xor t1
  refine gate_step xor (Or.inl (Or.inl (mem (β 0)))) (Or.inl (Or.inr rfl)) ?_
  -- v = b0 xor t2
  refine gate_step xor (Or.inl (Or.inl (Or.inl (mem (β 0))))) (Or.inl (Or.inr rfl)) ?_
  -- i1 = !a0 || u
  refine gate_step (fun p q => !p || q) (Or.inl (Or.inl (Or.inl (Or.inl (mem (α 0))))))
    (Or.inl (Or.inr rfl)) ?_
  -- i2 = !u || v
  refine gate_step (fun p q => !p || q) (Or.inl (Or.inl (Or.inr rfl))) (Or.inl (Or.inr rfl)) ?_
  -- i3 = !v || c0
  refine gate_step (fun p q => !p || q) (Or.inl (Or.inl (Or.inr rfl)))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem (γ 0)))))))) ?_
  -- A1 = i1 && i2
  refine gate_step and (Or.inl (Or.inl (Or.inr rfl))) (Or.inl (Or.inr rfl)) ?_
  -- A2 = A1 && i3
  refine gate_step and (Or.inr rfl) (Or.inl (Or.inr rfl)) ?_
  refine Synthesis.of_mem (Or.inr ?_)
  funext x
  simp only [Function.comp, val_two]
  cases x (α 0) <;> cases x (α 1) <;> cases x (β 0) <;> cases x (β 1) <;>
    cases x (γ 0) <;> cases x (γ 1) <;> decide

theorem allLe_add_one {n w : ℕ} (k : ℕ) (x : Fin (n * w) → Bool) :
    allLe (n := n) (w := w) (k + 1) x = (allLe k x && adjLe k x) := by
  rw [Bool.eq_iff_iff]
  simp only [allLe, decide_eq_true_iff, Bool.and_eq_true]
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
    · exact h1 i h
    · exact h2

theorem allLe_zero {n w : ℕ} (x : Fin (n * w) → Bool) : allLe (n := n) (w := w) 0 x = true := by
  simp [allLe]

/-- The comparisons `k` and `k + 1` (keys `k, k+1, k+2`) in 9 gates. -/
theorem adjPair_synth {n : ℕ} (k : ℕ) (h : k + 2 < n) :
    Synthesis B2 (inputs (n * 2)) {fun x => adjLe (n := n) (w := 2) k x && adjLe (k + 1) x} 9 := by
  have := block_synth (N := n * 2) (fun j => pos ⟨k, by omega⟩ j) (fun j => pos ⟨k + 1, by omega⟩ j)
    (fun j => pos ⟨k + 2, h⟩ j) (s := inputs _) subset_rfl
  convert this using 2
  funext x
  simp only [adjLe, show k + 1 < n by omega, show k + 1 + 1 < n by omega, ↓reduceDIte]
  rfl

theorem adj_synth {n : ℕ} (k : ℕ) (h : k + 1 < n) :
    Synthesis B2 (inputs (n * 2)) {adjLe (n := n) (w := 2) k} 5 :=
  adjLe_synth basisCosts_B2 (w := 1) k h

/-- The first `2 j + 2` comparisons in `10 j + 9` gates. -/
theorem allLe_even_synth {n : ℕ} (j : ℕ) (h : 2 * j + 3 ≤ n) :
    Synthesis B2 (inputs (n * 2)) {allLe (n := n) (w := 2) (2 * j + 2)} (10 * j + 9) := by
  induction j with
  | zero =>
    have := adjPair_synth (n := n) 0 (by omega)
    convert this using 2
    funext x
    rw [allLe_add_one, allLe_add_one, allLe_zero]; simp
  | succ j ih =>
    have := (ih (by omega)).combine (adjPair_synth (2 * j + 2) (by omega)) (b2_gate _ _ and)
    rw [show 10 * (j + 1) + 9 = 10 * j + 9 + 9 + 1 by ring]
    convert this using 2
    funext x
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring, allLe_add_one, allLe_add_one]
    simp [Bool.and_assoc]

/-- **Checker for two-bit keys**: `5 n - 5` gates for every `n ≥ 2`, and `5 n - 6` for odd `n`. -/
theorem exists_checker_B2_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * 2) 1, ChecksSorted B2 C ∧
      C.size + n % 2 ≤ 5 * n - 5 := by
  have key : ∃ c, Synthesis B2 (inputs (n * 2)) {allLe (n := n) (w := 2) (n - 1)} c ∧
      c + n % 2 ≤ 5 * n - 5 := by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 3 ∨ n = 2 * j + 2 := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m - 1, Or.inr (by omega)⟩
      · exact ⟨m - 1, Or.inl (by omega)⟩
    · refine ⟨10 * j + 9, ?_, by omega⟩
      simpa using allLe_even_synth (n := 2 * j + 3) j le_rfl
    · rcases j with _ | j
      · refine ⟨5, ?_, by omega⟩
        convert adj_synth (n := 2) 0 (by omega) using 2
        funext x
        rw [show 2 * 0 + 2 - 1 = 0 + 1 by rfl, allLe_add_one, allLe_zero]; simp
      · refine ⟨10 * j + 9 + 5 + 1, ?_, by omega⟩
        have := (allLe_even_synth (n := 2 * (j + 1) + 2) j (by omega)).combine
          (adj_synth (2 * j + 2) (by omega)) (b2_gate _ _ and)
        convert this using 2
        funext x
        rw [show 2 * (j + 1) + 2 - 1 = 2 * j + 2 + 1 by omega, allLe_add_one]
  obtain ⟨c, hc, hle⟩ := key
  obtain ⟨C, hC, hsize⟩ := hc.exists_circuit
  refine ⟨C, fun x => ?_, by omega⟩
  rw [hC x, single_apply]
  exact allLe_eq_sorted x

/-- **Margin at `w = 2`**: for `n ≥ 3` every sorter has at least `2 + n % 2` more gates than
some checker (sorter `≥ 5 n - 3`, checker `≤ 5 n - 5 - n % 2`). -/
theorem margin_two_bit {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * 2) 1, ChecksSorted B2 K ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * 2) (n * 2), Sorts B2 S →
        K.size + 2 + n % 2 ≤ S.size := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2_two (n := n) (by omega)
  refine ⟨K, hK, fun S hS => ?_⟩
  have := BlockZero.sorter_bound n 2 hn (by norm_num) S hS
  omega

theorem strictSeparation_two_bit {n : ℕ} (hn : 2 ≤ n) : StrictSeparation n 2 := by
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · obtain rfl : n = 2 := by omega
    exact strictSeparation_two_key (by omega)
  · obtain ⟨K, hK, h⟩ := margin_two_bit h3
    exact ⟨K, hK, fun S hS => by have := h S hS; omega⟩

/-- **Both columns**: for every `n ≥ 2`, separation at `w = 1` and at `w = 2`. -/
theorem strictSeparation_one_two {n : ℕ} (hn : 2 ≤ n) :
    StrictSeparation n 1 ∧ StrictSeparation n 2 :=
  ⟨strictSeparation_one_bit hn, strictSeparation_two_bit hn⟩

end CheckerTwo
end SortVsCheck
