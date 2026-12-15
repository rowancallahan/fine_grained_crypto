module

public import SortVsCheck.Nand.WidthOne

/-!
# SIDE STATEMENT (NAND basis): best known NAND checkers

* `exists_checker_nand_one_exact`: one-bit keys, `3n - 4` gates (`n ≥ 2`). This is the
  `WidthOne` construction (`c = NAND(x_{k+1}, A k)`, `A (k+1) = NAND(O k, c)`,
  `O (k+1) = NAND(c, A (k+1))`) without the last, unused `O` gate. SAT (data/machine,
  `nand_study.md` §1b) shows `3n - 4` is optimal for `n = 3, 4, 5`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

open scoped Classical

/-- `3k - 1` gates for `allLe k`: the `3k`-gate family of `syn_one` without the final `O`. -/
theorem syn_one_last {n : ℕ} : ∀ k, 1 ≤ k → k < n →
    Synthesis nandI (inputs (n * 1)) {allLe (n := n) (w := 1) k} (3 * k - 1)
  | 0, h, _ => absurd h (by omega)
  | 1, _, hn => by
    have hx0 := xv_mem (n := n) (i := 0) (by omega)
    have hx1 := xv_mem (n := n) (i := 1) hn
    have e0 : allLe (n := n) (w := 1) 0 = fun _ => true := by funext z; simp [allLe]
    have eo0 : orK (n := n) 0 = xv 0 := by funext z; simp [orK]
    have ec : nd (xv (n := n) 1) (allLe (n := n) (w := 1) 0) = nd (xv 1) (xv 1) := by
      rw [e0]; funext z; simp [nd]
    have hA := step_A (n := n) (k := 0) hn
    rw [eo0, ec] at hA
    set c := nd (xv (n := n) 1) (xv 1)
    have g1 : Synthesis nandI (inputs (n * 1)) {c} 1 := nand_gate hx1 hx1
    have g2 := g1.comp (nand_gate (f := xv 0) (g := c) (Or.inl hx0) (Or.inr rfl))
    rw [show (0 + 1 : ℕ) = 1 from rfl] at hA
    refine g2.mono subset_rfl ?_ (by omega)
    intro f hf
    simp only [Set.mem_singleton_iff] at hf
    rw [hf, hA]; simp
  | k + 2, _, hn => by
    have ih := syn_one (n := n) (k + 1) (by omega) (by omega)
    have hx := xv_mem (n := n) (i := k + 2) hn
    have hA := step_A (n := n) (k := k + 1) hn
    set A := allLe (n := n) (w := 1) (k + 1)
    set O := orK (n := n) (k + 1)
    set c := nd (xv (n := n) (k + 2)) A
    have g1 := ih.comp (nand_gate (f := xv (k + 2)) (g := A) (Or.inl hx) (Or.inr (Or.inl rfl)))
    have g2 := g1.comp (nand_gate (f := O) (g := c) (Or.inr (Or.inl (Or.inr rfl)))
      (Or.inr (Or.inr rfl)))
    refine g2.mono subset_rfl ?_ (by omega)
    intro f hf
    simp only [Set.mem_singleton_iff] at hf
    rw [hf, hA]; simp

/-- **NAND checker, one-bit keys, `3n - 4` gates** (`n ≥ 2`; optimal for `n ≤ 5` by SAT). -/
theorem exists_checker_nand_one_exact {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Circuit nandSig (n * 1) 1, ChecksSorted nandI C ∧ C.size ≤ 3 * n - 4 := by
  obtain ⟨C, hC, hs⟩ := (syn_one_last (n := n) (n - 1) (by omega) (by omega)).exists_circuit
  refine ⟨C, fun x => ?_, by omega⟩
  rw [hC x, single_apply]
  exact allLe_eq_sorted x

end SortVsCheck.Nand
