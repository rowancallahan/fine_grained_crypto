module

public import SortVsCheck.Nand.Transfer

/-!
# SIDE STATEMENT: NAND basis. Linear-size sortedness checker

The `exists_checker` construction of `SortVsCheck.Checker`, with NAND costs: `!a || b` at cost
`L = 2`, the carry step `mux` at cost `M = 5` (five NANDs), AND at cost `A = 2`. The repo's
`BasisCosts` also demands a one-gate constant from nothing, which NAND cannot do, so the
generic part is copied here with that field dropped (it is only used for degenerate `n ≤ 1`).
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

variable (L M A : ℕ)

/-- SIDE STATEMENT: NAND basis. `BasisCosts` without the constant field. -/
structure BasisCostsNC (I : Interpretation nandSig Bool) : Prop where
  le1 : ∀ {N : ℕ} (s : Set ((Fin N → Bool) → Bool)) (f g : (Fin N → Bool) → Bool),
    f ∈ s → g ∈ s → Synthesis I s {fun x => !f x || g x} L
  mux : ∀ {N : ℕ} (s : Set ((Fin N → Bool) → Bool)) (f g h : (Fin N → Bool) → Bool),
    f ∈ s → g ∈ s → h ∈ s → Synthesis I s {fun x => SortVsCheck.mux (f x) (g x) (h x)} M
  and : ∀ {N : ℕ} (f g : (Fin N → Bool) → Bool),
    Synthesis I {f, g} {fun x => f x && g x} A

variable {L M A} (hB : BasisCostsNC L M A nandI)
include hB

theorem cmp_synth {N w : ℕ} (α β : Fin w → Fin N) {s : Set ((Fin N → Bool) → Bool)}
    (hin : inputs N ⊆ s) {c : (Fin N → Bool) → Bool} {k : ℕ} (hc : Synthesis nandI s {c} k) :
    Synthesis nandI s {fun x => cmp (x ∘ α) (x ∘ β) (c x)} (k + M * w) := by
  induction w generalizing c k with
  | zero => exact hc
  | succ w ih =>
    have hstep : Synthesis nandI s
        {fun x => SortVsCheck.mux (x (α (Fin.last w))) (x (β (Fin.last w))) (c x)} (k + M) :=
      hc.trans (hB.mux _ _ _ _ (Or.inl (hin ⟨_, rfl⟩)) (Or.inl (hin ⟨_, rfl⟩)) (Or.inr rfl))
    have := ih (fun j => α j.castSucc) (fun j => β j.castSucc) hstep
    rw [show k + M * (w + 1) = k + M + M * w by ring]
    exact this

theorem le_synth {N w : ℕ} (α β : Fin (w + 1) → Fin N) {s : Set ((Fin N → Bool) → Bool)}
    (hin : inputs N ⊆ s) :
    Synthesis nandI s {fun x => decide (val (x ∘ α) ≤ val (x ∘ β))} (L + M * w) := by
  have h1 := hB.le1 s (fun x => x (α (Fin.last w))) (fun x => x (β (Fin.last w)))
    (hin ⟨_, rfl⟩) (hin ⟨_, rfl⟩)
  have := cmp_synth hB (fun j => α j.castSucc) (fun j => β j.castSucc) hin h1
  convert this using 2
  funext x
  rw [← show cmp (x ∘ α) (x ∘ β) true = decide (val (x ∘ α) ≤ val (x ∘ β)) by rw [cmp_eq]; rfl]
  simp only [cmp, SortVsCheck.mux, Function.comp]
  congr 1
  cases x (α (Fin.last w)) <;> cases x (β (Fin.last w)) <;> rfl

theorem adjLe_synth {n w : ℕ} (i : ℕ) (h : i + 1 < n) :
    Synthesis nandI (inputs (n * (w + 1))) {adjLe (n := n) (w := w + 1) i} (L + M * w) := by
  have := le_synth hB (N := n * (w + 1)) (fun j => pos ⟨i, by omega⟩ j)
    (fun j => pos ⟨i + 1, h⟩ j) (s := inputs _) subset_rfl
  have e : adjLe (n := n) (w := w + 1) i =
      fun x => decide (val (x ∘ fun j => pos ⟨i, by omega⟩ j) ≤
        val (x ∘ fun j => pos ⟨i + 1, h⟩ j)) := by
    funext x
    simp only [adjLe, h, ↓reduceDIte]
    rfl
  rw [e]
  exact this

theorem allLe_synth {n w : ℕ} (k : ℕ) (hk : k + 2 ≤ n) :
    Synthesis nandI (inputs (n * (w + 1))) {allLe (n := n) (w := w + 1) (k + 1)}
      ((k + 1) * (L + M * w) + k * A) := by
  induction k with
  | zero =>
    have := adjLe_synth hB (w := w) 0 (by omega : 0 + 1 < n)
    have e : allLe (n := n) (w := w + 1) (0 + 1) = adjLe 0 := by
      funext x; simp [allLe]
    rw [e, show (0 + 1) * (L + M * w) + 0 * A = L + M * w by ring]
    exact this
  | succ k ih =>
    have := (ih (by omega)).combine (adjLe_synth hB (w := w) (k + 1) (by omega)) (hB.and _ _)
    have e : allLe (n := n) (w := w + 1) (k + 1 + 1) =
        fun x => allLe (k + 1) x && adjLe (k + 1) x := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [allLe, decide_eq_true_iff, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h (k + 1) (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
        · exact h1 i h
        · exact h2
    rw [e, show (k + 1 + 1) * (L + M * w) + (k + 1) * A =
      (k + 1) * (L + M * w) + k * A + (L + M * w) + A by ring]
    exact this

/-- Generic checker bound: `(n - 1) * (L + M * (w - 1)) + (n - 2) * A` gates. -/
theorem exists_checker_nc {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit nandSig (n * w) 1, ChecksSorted nandI C ∧
      C.size ≤ (n - 1) * (L + M * (w - 1)) + (n - 2) * A := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨C, hC, hsize⟩ := (allLe_synth hB (n := n + 2) (w := w) n le_rfl).exists_circuit
  refine ⟨C, fun x => ?_, by simpa using hsize⟩
  rw [hC x, single_apply]
  exact allLe_eq_sorted x

omit hB

/-- NAND costs: `!a || b` in 2, `mux` in 5, AND in 2. -/
theorem basisCostsNC_nand : BasisCostsNC 2 5 2 nandI where
  le1 s f g hf hg := by
    have := gadN (S := s) (base := [f, g]) (d := f) hf (by simp) (by simp [hf, hg]) [(1, 1), (0, 2)] 3
    convert this using 2
    funext x; cases hA : f x <;> cases hB : g x <;> simp [run, nd, hA, hB]
  mux s f g h hf hg hh := by
    have := gadN (S := s) (base := [f, g, h]) (d := f) hf (by simp) (by simp [hf, hg, hh])
      [(0, 1), (0, 3), (1, 3), (2, 4), (5, 6)] 7
    convert this using 2
    funext x
    cases hA : f x <;> cases hB : g x <;> cases hC : h x <;>
      simp [run, nd, SortVsCheck.mux, hA, hB, hC]
  and f g := by
    have := gadN (S := {f, g}) (base := [f, g]) (d := f) (by simp) (by simp) (by simp)
      [(0, 1), (2, 2)] 3
    convert this using 2
    funext x; cases hA : f x <;> cases hB : g x <;> simp [run, nd, hA, hB]

/-- **SIDE STATEMENT (NAND basis), checker upper bound.** For `n ≥ 2`, `w ≥ 1` there is a NAND
checker with at most `(n - 1) * (5 * w - 3) + 2 * (n - 2)` gates. -/
theorem exists_checker_nand {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit nandSig (n * w) 1, ChecksSorted nandI C ∧
      C.size ≤ (n - 1) * (5 * w - 3) + 2 * (n - 2) := by
  obtain ⟨C, hC, hs⟩ := exists_checker_nc basisCostsNC_nand hn hw
  refine ⟨C, hC, hs.trans (le_of_eq ?_)⟩
  have : 2 + 5 * (w - 1) = 5 * w - 3 := by omega
  rw [this, Nat.mul_comm (n - 2) 2]

/-- NAND checker with at most `5 * n * w` gates, `n, w ≥ 1`... for `n ≥ 2`. -/
theorem exists_checker_nand_linear {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit nandSig (n * w) 1, ChecksSorted nandI C ∧ C.size ≤ 5 * n * w := by
  obtain ⟨C, hC, hs⟩ := exists_checker_nand hn hw
  refine ⟨C, hC, hs.trans ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have e1 : 5 * (w + 1) - 3 = 5 * w + 2 := by omega
  have e2 : n + 2 - 1 = n + 1 := by omega
  have e3 : n + 2 - 2 = n := by omega
  rw [e1, e2, e3]
  nlinarith [Nat.zero_le (n * w)]

end SortVsCheck.Nand
