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

/-! ### Best NAND checker for `w ≥ 2`: carries over all but the MSB, MSB steps shared in pairs -/

/-- `cmp` on `w + 1` bits peels the most significant bit last. -/
theorem cmp_succ_msb : ∀ {w : ℕ} (a b : Fin (w + 1) → Bool) (c : Bool),
    cmp a b c = SortVsCheck.mux (a 0) (b 0) (cmp (fun j => a j.succ) (fun j => b j.succ) c)
  | 0, a, b, c => by simp [cmp]
  | w + 1, a, b, c => by
    rw [cmp, cmp_succ_msb (fun j => a j.castSucc) (fun j => b j.castSucc), cmp]
    rfl

/-- Carry of the comparison of keys `i, i + 1` over all bits but the most significant one. -/
def tailR {n v : ℕ} (i : ℕ) (h : i + 1 < n) (x : Fin (n * (v + 2)) → Bool) : Bool :=
  cmp (fun j : Fin (v + 1) => x (pos ⟨i, by omega⟩ j.succ))
    (fun j : Fin (v + 1) => x (pos ⟨i + 1, h⟩ j.succ)) true

theorem adjLe_eq_mux {n v : ℕ} (i : ℕ) (h : i + 1 < n) (x : Fin (n * (v + 2)) → Bool) :
    adjLe (n := n) (w := v + 2) i x =
      SortVsCheck.mux (x (pos ⟨i, by omega⟩ 0)) (x (pos ⟨i + 1, h⟩ 0)) (tailR (v := v) i h x) := by
  simp only [adjLe, h, ↓reduceDIte]
  rw [← show cmp (key x ⟨i, by omega⟩) (key x ⟨i + 1, h⟩) true =
      decide (val (key x ⟨i, by omega⟩) ≤ val (key x ⟨i + 1, h⟩)) by rw [cmp_eq]; rfl]
  rw [cmp_succ_msb]
  rfl

theorem tail_synth {n v : ℕ} (i : ℕ) (h : i + 1 < n) :
    Synthesis nandI (inputs (n * (v + 2))) {tailR (v := v) i h} (2 + 5 * v) := by
  have hin : (inputs (n * (v + 2)) : Set ((Fin (n * (v + 2)) → Bool) → Bool)) ⊆ inputs _ :=
    subset_rfl
  have h1 := basisCostsNC_nand.le1 (inputs (n * (v + 2)))
    (fun x => x (pos ⟨i, by omega⟩ (Fin.last v).succ)) (fun x => x (pos ⟨i + 1, h⟩ (Fin.last v).succ))
    ⟨_, rfl⟩ ⟨_, rfl⟩
  have := cmp_synth basisCostsNC_nand
    (fun j : Fin v => pos (n := n) (w := v + 2) ⟨i, by omega⟩ j.castSucc.succ)
    (fun j : Fin v => pos (n := n) (w := v + 2) ⟨i + 1, h⟩ j.castSucc.succ) hin h1
  convert this using 2
  funext x
  simp only [tailR, cmp, SortVsCheck.mux, Function.comp]
  congr 1
  cases x (pos ⟨i, by omega⟩ (Fin.last v).succ) <;> cases x (pos ⟨i + 1, h⟩ (Fin.last v).succ) <;> rfl

/-- The 11-gate NAND gadget: `[a ≤ b] ∧ [b ≤ c]` from the three MSBs and the two carries. -/
def gadgetList : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (0, 6), (3, 6), (5, 8), (7, 8), (4, 9), (2, 10), (11, 12), (7, 13), (14, 14)]

theorem group_synth {n v : ℕ} (k : ℕ) (hk : k + 2 < n) :
    Synthesis nandI (inputs (n * (v + 2)))
      {fun x => adjLe (n := n) (w := v + 2) k x && adjLe (n := n) (w := v + 2) (k + 1) x}
      (2 * (2 + 5 * v) + 11) := by
  have t1 := tail_synth (n := n) (v := v) k (by omega)
  have t2 := tail_synth (n := n) (v := v) (k + 1) (by omega)
  have u := t1.union t2
  have hS : ∀ i : Fin (n * (v + 2)), (fun x : Fin (n * (v + 2)) → Bool => x i) ∈
      inputs (n * (v + 2)) ∪ ({tailR (v := v) k (by omega)} ∪ {tailR (v := v) (k + 1) hk}) :=
    fun i => Or.inl ⟨i, rfl⟩
  have g := gadN (N := n * (v + 2))
    (S := inputs (n * (v + 2)) ∪ ({tailR (v := v) k (by omega)} ∪ {tailR (v := v) (k + 1) hk}))
    (base := [fun x => x (pos ⟨k, by omega⟩ 0), fun x => x (pos ⟨k + 1, by omega⟩ 0),
      fun x => x (pos ⟨k + 2, hk⟩ 0), tailR (v := v) k (by omega), tailR (v := v) (k + 1) hk])
    (d := fun x => x (pos ⟨k, by omega⟩ 0)) (hS _) (by simp) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact hS _
      · exact hS _
      · exact hS _
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)) gadgetList 15
  have := u.trans g
  refine this.mono subset_rfl ?_ (by simp [gadgetList]; omega)
  intro f hf
  rw [Set.mem_singleton_iff] at hf ⊢
  rw [hf]
  funext x
  rw [adjLe_eq_mux k (by omega), adjLe_eq_mux (k + 1) hk]
  simp only [gadgetList, run, SortVsCheck.mux, List.getD_eq_getElem?_getD]
  simp
  simp only [nd]
  cases x (pos ⟨k, by omega⟩ 0) <;> cases x (pos ⟨k + 1, by omega⟩ 0) <;>
    cases x (pos ⟨k + 2, hk⟩ 0) <;> cases tailR (v := v) k (by omega) x <;>
    cases tailR (v := v) (k + 1) hk x <;> simp

/-- Gate count of the first `m` adjacent comparisons. -/
def chainCost (v m : ℕ) : ℕ := m * (2 + 5 * v) + 11 * (m / 2) + 5 * (m % 2) + 2 * ((m + 1) / 2 - 1)

theorem allLe_two {n w : ℕ} (x : Fin (n * w) → Bool) :
    allLe (n := n) (w := w) 2 x = (adjLe (n := n) (w := w) 0 x && adjLe (n := n) (w := w) 1 x) := by
  rw [Bool.eq_iff_iff]
  simp only [allLe, decide_eq_true_iff, Bool.and_eq_true]
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h0
    · exact h1

theorem allLe_add_two {n w : ℕ} (j : ℕ) (x : Fin (n * w) → Bool) :
    allLe (n := n) (w := w) (j + 2) x =
      (allLe (n := n) (w := w) j x && (adjLe (n := n) (w := w) j x && adjLe (n := n) (w := w) (j + 1) x)) := by
  rw [Bool.eq_iff_iff]
  simp only [allLe, decide_eq_true_iff, Bool.and_eq_true]
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h j (by omega), h (j + 1) (by omega)⟩
  · rintro ⟨h1, h2, h3⟩ i hi
    rcases Nat.lt_or_ge i j with h | h
    · exact h1 i h
    · obtain rfl | rfl : i = j ∨ i = j + 1 := by omega
      · exact h2
      · exact h3

theorem chain_synth {n v : ℕ} : ∀ m, 1 ≤ m → m < n →
    Synthesis nandI (inputs (n * (v + 2))) {allLe (n := n) (w := v + 2) m} (chainCost v m)
  | 0, h, _ => absurd h (by omega)
  | 1, _, hn => by
    have := adjLe_synth basisCostsNC_nand (n := n) (w := v + 1) 0 (by omega)
    have e : allLe (n := n) (w := v + 2) 1 = adjLe 0 := by
      funext x; simp [allLe]
    rw [e]
    refine this.mono subset_rfl subset_rfl ?_
    simp [chainCost]; omega
  | 2, _, hn => by
    have := group_synth (n := n) (v := v) 0 (by omega)
    have e : allLe (n := n) (w := v + 2) 2 = fun x => adjLe 0 x && adjLe 1 x := by
      funext x; exact allLe_two x
    rw [e]
    refine this.mono subset_rfl subset_rfl ?_
    simp [chainCost]
  | j + 3, _, hn => by
    have ih := chain_synth (n := n) (v := v) (j + 1) (by omega) (by omega)
    have := ih.combine (group_synth (n := n) (v := v) (j + 1) (by omega)) (basisCostsNC_nand.and _ _)
    have e : allLe (n := n) (w := v + 2) (j + 3) =
        fun x => allLe (j + 1) x && (adjLe (j + 1) x && adjLe (j + 1 + 1) x) := by
      funext x; exact allLe_add_two (j + 1) x
    rw [e]
    refine this.mono subset_rfl subset_rfl ?_
    unfold chainCost
    have e1 : (j + 3) * (2 + 5 * v) = (j + 1) * (2 + 5 * v) + 2 * (2 + 5 * v) := by ring
    rw [e1]
    generalize (j + 1) * (2 + 5 * v) = q
    omega

/-- The explicit bound: with `p = n - 1` pairs, `p (5w - 8) + 11 ⌊p/2⌋ + 5 (p mod 2) +
2 (⌈p/2⌉ - 1)`, i.e. `5pw - 3p/2 - 2` for even `p`. -/
def bestB (n w : ℕ) : ℕ :=
  (n - 1) * (5 * w - 8) + 11 * ((n - 1) / 2) + 5 * ((n - 1) % 2) + 2 * ((n - 1 + 1) / 2 - 1)

/-- **NAND checker, `w ≥ 2`: `5pw - 1.5p - 2` gates for `p = n - 1` even.** -/
theorem exists_checker_nand_best {n w : ℕ} (hn : 2 ≤ n) (hw : 2 ≤ w) :
    ∃ C : Circuit nandSig (n * w) 1, ChecksSorted nandI C ∧ C.size ≤ bestB n w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
  obtain ⟨C, hC, hs⟩ := (chain_synth (n := n) (v := v) (n - 1) (by omega) (by omega)).exists_circuit
  refine ⟨C, fun x => ?_, ?_⟩
  · rw [hC x, single_apply]
    exact allLe_eq_sorted x
  · refine hs.trans (le_of_eq ?_)
    unfold chainCost bestB
    have : 5 * (v + 2) - 8 = 2 + 5 * v := by omega
    rw [this]

/-- The new bound beats `exists_checker_nand`'s `5nw - n - 5w - 1` for `n ≥ 3`. -/
theorem bestB_lt {n w : ℕ} (hn : 3 ≤ n) (hw : 2 ≤ w) : bestB n w + 5 * w + n + 1 ≤ 5 * n * w := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
  unfold bestB
  have e0 : 5 * (v + 2) - 8 = 5 * v + 2 := by omega
  have e1 : (p + 1 - 1) * (5 * v + 2) = 5 * (p * v) + 2 * p := by
    rw [Nat.add_sub_cancel]; ring
  have e2 : 5 * (p + 1) * (v + 2) = 5 * (p * v) + 10 * p + 5 * v + 10 := by ring
  rw [e0, e1, e2]
  generalize p * v = q
  omega

#print axioms exists_checker_nand_best
#print axioms bestB_lt

end SortVsCheck.Nand
