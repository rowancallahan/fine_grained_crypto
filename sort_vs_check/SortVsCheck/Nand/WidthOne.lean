module

public import SortVsCheck.Nand.Checker
public import SortVsCheck.Nand.PerBitKill

/-!
# SIDE STATEMENT (NAND basis): the width-one column

A NAND checker for `n` one-bit keys with `3(n - 1)` gates, three per key: with
`A k` = "keys `0..k` are sorted" and `O k` = "some key among `0..k` is `1`",
* `c = NAND(x_{k+1}, A k)`,
* `A (k+1) = NAND(O k, c)`,
* `O (k+1) = NAND(c, A (k+1))`.
Against `nand_sorter_perbit` (`≥ 3n - 2` at `w = 1`) this gives `StrictSeparationNand n 1` for all
`n ≥ 2`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

open scoped Classical

/-- Key `i` (one bit), `false` when out of range. -/
def xv {n : ℕ} (i : ℕ) : BF (n * 1) := fun z => if h : i < n then z (pos ⟨i, h⟩ 0) else false

/-- Some key among `0..k` is `1`. -/
def orK {n : ℕ} (k : ℕ) : BF (n * 1) := fun z => decide (∃ i ≤ k, xv (n := n) i z = true)

theorem val_one (b : Fin 1 → Bool) : val b = (b 0).toNat := by
  simp [val]

theorem adjLe_one {n : ℕ} {i : ℕ} (h : i + 1 < n) (z : Fin (n * 1) → Bool) :
    adjLe (n := n) (w := 1) i z = (!xv (n := n) i z || xv (n := n) (i + 1) z) := by
  simp only [adjLe, h, ↓reduceDIte, xv, show i < n by omega, key, val_one]
  cases z (pos ⟨i, by omega⟩ 0) <;> cases z (pos ⟨i + 1, h⟩ 0) <;> simp

theorem allLe_mono {n : ℕ} {k : ℕ} (hk : k < n) {z : Fin (n * 1) → Bool}
    (hA : allLe (n := n) (w := 1) k z = true) :
    ∀ i ≤ k, xv (n := n) i z = true → xv (n := n) k z = true := by
  intro i hi hx
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            exact hx
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · have hA' : allLe (n := n) (w := 1) k z = true := by
        simp only [allLe, decide_eq_true_eq] at hA ⊢
        exact fun j hj => hA j (by omega)
      have hk' := ih (by omega) hA' (by omega)
      have := (by simpa [allLe] using hA : ∀ j < k + 1, adjLe (n := n) (w := 1) j z = true) k
        (by omega)
      rw [adjLe_one (by omega)] at this
      simpa [hk'] using this
    · exact hx

theorem allLe_succ {n : ℕ} {k : ℕ} (z : Fin (n * 1) → Bool) :
    allLe (n := n) (w := 1) (k + 1) z = (allLe (n := n) (w := 1) k z && adjLe (n := n) (w := 1) k z) := by
  rw [Bool.eq_iff_iff]
  simp only [allLe, decide_eq_true_iff, Bool.and_eq_true]
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
    · exact h1 i h
    · exact h2

theorem orK_succ {n : ℕ} (k : ℕ) (z : Fin (n * 1) → Bool) :
    orK (n := n) (k + 1) z = (orK (n := n) k z || xv (n := n) (k + 1) z) := by
  rw [Bool.eq_iff_iff]
  simp only [orK, decide_eq_true_iff, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact Or.inl ⟨i, by omega, hx⟩
    · exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by omega, hx⟩
    · exact ⟨k + 1, le_rfl, hx⟩

theorem step_A {n : ℕ} {k : ℕ} (hk : k + 1 < n) :
    allLe (n := n) (w := 1) (k + 1) =
      nd (orK (n := n) k) (nd (xv (n := n) (k + 1)) (allLe (n := n) (w := 1) k)) := by
  funext z
  rw [allLe_succ, adjLe_one hk]
  simp only [nd]
  cases hO : orK (n := n) k z
  · -- all keys `0..k` are `0`
    have h0 : ∀ i ≤ k, xv (n := n) i z = false := by
      intro i hi; by_contra h
      have : orK (n := n) k z = true := by
        simp only [orK, decide_eq_true_iff]; exact ⟨i, hi, by simpa using h⟩
      rw [hO] at this; simp at this
    have hA : allLe (n := n) (w := 1) k z = true := by
      simp only [allLe, decide_eq_true_iff]
      intro i hi
      rw [adjLe_one (by omega), h0 i (by omega)]; rfl
    simp [hA, h0 k le_rfl]
  · obtain ⟨i, hi, hx⟩ : ∃ i ≤ k, xv (n := n) i z = true := by simpa [orK] using hO
    cases hA : allLe (n := n) (w := 1) k z
    · simp
    · simp [allLe_mono (by omega) hA i hi hx]

theorem step_O {n : ℕ} {k : ℕ} (hk : k + 1 < n) :
    orK (n := n) (k + 1) =
      nd (nd (xv (n := n) (k + 1)) (allLe (n := n) (w := 1) k)) (allLe (n := n) (w := 1) (k + 1)) := by
  funext z
  have hA := congrFun (step_A (n := n) hk) z
  rw [orK_succ]
  simp only [nd] at hA ⊢
  have hsub : allLe (n := n) (w := 1) (k + 1) z = true → allLe (n := n) (w := 1) k z = true := by
    rw [allLe_succ]; intro h; simp only [Bool.and_eq_true] at h; exact h.1
  revert hA hsub
  cases orK (n := n) k z <;> cases xv (n := n) (k + 1) z <;>
    cases allLe (n := n) (w := 1) k z <;> cases allLe (n := n) (w := 1) (k + 1) z <;> simp

theorem xv_mem {n : ℕ} {i : ℕ} (h : i < n) : xv (n := n) i ∈ inputs (n * 1) :=
  ⟨pos ⟨i, h⟩ 0, by funext z; simp [xv, h]⟩

/-- Three gates per key. -/
theorem syn_one {n : ℕ} : ∀ k, 1 ≤ k → k < n →
    Synthesis nandI (inputs (n * 1)) {allLe (n := n) (w := 1) k, orK (n := n) k} (3 * k)
  | 0, h, _ => absurd h (by omega)
  | 1, _, hn => by
    have hx0 := xv_mem (n := n) (i := 0) (by omega)
    have hx1 := xv_mem (n := n) (i := 1) hn
    have e0 : allLe (n := n) (w := 1) 0 = fun _ => true := by funext z; simp [allLe]
    have eo0 : orK (n := n) 0 = xv 0 := by funext z; simp [orK]
    have ec : nd (xv (n := n) 1) (allLe (n := n) (w := 1) 0) = nd (xv 1) (xv 1) := by
      rw [e0]; funext z; simp [nd]
    have hA := step_A (n := n) (k := 0) hn
    have hO := step_O (n := n) (k := 0) hn
    rw [eo0, ec] at hA; rw [ec] at hO
    set c := nd (xv (n := n) 1) (xv 1)
    have g1 : Synthesis nandI (inputs (n * 1)) {c} 1 := nand_gate hx1 hx1
    have g2 := g1.comp (nand_gate (f := xv 0) (g := c) (Or.inl hx0) (Or.inr rfl))
    have g3 := g2.comp (nand_gate (f := c) (g := nd (xv 0) c) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)))
    rw [show (0 + 1 : ℕ) = 1 from rfl] at hA hO
    refine g3.mono subset_rfl ?_ le_rfl
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · rw [hA]; simp
    · rw [hO, hA]; simp
  | k + 2, _, hn => by
    have ih := syn_one (n := n) (k + 1) (by omega) (by omega)
    have hx := xv_mem (n := n) (i := k + 2) hn
    have hA := step_A (n := n) (k := k + 1) hn
    have hO := step_O (n := n) (k := k + 1) hn
    set A := allLe (n := n) (w := 1) (k + 1)
    set O := orK (n := n) (k + 1)
    set c := nd (xv (n := n) (k + 2)) A
    have g1 := ih.comp (nand_gate (f := xv (k + 2)) (g := A) (Or.inl hx) (Or.inr (Or.inl rfl)))
    have g2 := g1.comp (nand_gate (f := O) (g := c) (Or.inr (Or.inl (Or.inr rfl)))
      (Or.inr (Or.inr rfl)))
    have g3 := g2.comp (nand_gate (f := c) (g := nd O c) (Or.inr (Or.inl (Or.inr rfl)))
      (Or.inr (Or.inr rfl)))
    refine g3.mono subset_rfl ?_ ?_
    · intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · rw [hA]; simp
      · rw [hO, hA]; simp
    · omega

/-- **NAND checker, one-bit keys**: `3(n - 1)` gates. -/
theorem exists_checker_nand_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Circuit nandSig (n * 1) 1, ChecksSorted nandI C ∧ C.size ≤ 3 * n - 3 := by
  have h := (syn_one (n := n) (n - 1) (by omega) (by omega)).mono subset_rfl
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) (le_refl _)
  obtain ⟨C, hC, hs⟩ := h.exists_circuit
  refine ⟨C, fun x => ?_, by omega⟩
  rw [hC x, single_apply]
  exact allLe_eq_sorted x

/-- **PROVED.** NAND strict separation for one-bit keys, every `n ≥ 2`. -/
theorem strictSeparationNand_one {n : ℕ} (hn : 2 ≤ n) : StrictSeparationNand n 1 := by
  obtain ⟨K, hK, hs⟩ := exists_checker_nand_one hn
  refine ⟨K, hK, fun S hS => ?_⟩
  have := nand_sorter_perbit hn le_rfl S hS
  omega

end SortVsCheck.Nand
