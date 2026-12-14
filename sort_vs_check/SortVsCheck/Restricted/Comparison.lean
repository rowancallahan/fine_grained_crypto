module

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Basic

/-!
# Sorting vs checking in the comparison (query) model

**Model.** A program is a `FreeM (LEQuery α)` tree: its only access to the data is the
comparison query `a ≤ b ?` (one `Bool` answer), and any amount of pure computation between
queries is uncharged. Cost is the number of queries along the path an oracle selects
(`FreeM.countQueries`). Correctness (`IsSort`, `IsCheck`) is demanded for every oracle that
implements a total preorder-like relation `r` (total, transitive; for checkers also
antisymmetric, which only weakens the hypothesis and so strengthens the lower bound).

**Results.**
* `checkAdj` is a correct sortedness checker using at most `n - 1` comparisons
  (`checkAdj_isCheck`, `checkAdj_upperBound`).
* Every correct checker on `ℕ` needs at least `n - 1` comparisons on some length-`n`
  input (`IsCheck.lowerBound`), by an adversary argument: each adjacent pair must be compared.
* Every correct sorter needs at least `⌈log₂ n!⌉` comparisons (CSLib), and
  `⌈log₂ n!⌉ / (n - 1)` is unbounded (`clog_factorial_growth`).

**Caveat.** This is a statement about the comparison-query model only. It does NOT transfer
to general `B₂` circuits (or any model where the algorithm can inspect the bits of the keys),
where pure computation is charged and is not restricted to comparisons.
-/

@[expose] public section

namespace SortVsCheck.Restricted.Comparison

open Cslib Cslib.Query

variable {α β : Type}

/-- A correct sortedness checker: whenever the oracle implements a total transitive
antisymmetric relation `r`, the checker returns whether the input is `r`-sorted. -/
structure IsCheck (check : List α → FreeM (LEQuery α) Bool) : Prop where
  /-- Correctness under every order oracle. -/
  correct : ∀ (xs : List α) (oracle : {ι : Type} → LEQuery α ι → ι)
    (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] [Std.Antisymm r]
    (_ : ∀ a b, oracle (.le a b) = decide (r a b)),
    (check xs).eval oracle = decide (xs.Pairwise r)

/-- Check sortedness by comparing adjacent elements. -/
def checkAdj : List α → FreeM (LEQuery α) Bool
  | [] => pure true
  | [_] => pure true
  | a :: b :: t => do
    if (← LEQuery.ask a b) then checkAdj (b :: t) else pure false

@[simp] theorem checkAdj_nil : checkAdj ([] : List α) = pure true := rfl
@[simp] theorem checkAdj_singleton (a : α) : checkAdj [a] = pure true := rfl
theorem checkAdj_cons_cons (a b : α) (t : List α) :
    checkAdj (a :: b :: t) =
      (do if (← LEQuery.ask a b) then checkAdj (b :: t) else pure false) := rfl

theorem checkAdj_isCheck : IsCheck (checkAdj (α := α)) where
  correct xs oracle r _ _ _ _ horacle := by
    induction xs with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t =>
        have key : (a :: b :: t).Pairwise r ↔ r a b ∧ (b :: t).Pairwise r := by
          rw [← List.isChain_iff_pairwise, ← List.isChain_iff_pairwise,
            List.isChain_cons_cons]
        rw [checkAdj_cons_cons]
        simp only [FreeM.eval_bind, LEQuery.eval_ask, horacle]
        by_cases h : r a b
        · simp [h, ih, key]
        · simp [h, key]

theorem checkAdj_countQueries_le (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ xs : List α, (checkAdj xs).countQueries oracle ≤ xs.length - 1
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    have ih := checkAdj_countQueries_le oracle (b :: t)
    rw [checkAdj_cons_cons]
    simp only [FreeM.countQueries_bind, LEQuery.ask, FreeM.countQueries_lift]
    by_cases h : oracle (.le a b) = true <;> simp [h] at ih ⊢
    omega

theorem checkAdj_upperBound : UpperBound (checkAdj (α := α)) List.length (fun n => n - 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.sub_le_sub_right h 1)
    fun oracle xs => checkAdj_countQueries_le oracle xs

example : (checkAdj [1, 2, 3]).eval (LEQuery.oracleOf fun a b => decide (a ≤ b)) = true := by
  decide +kernel
example : (checkAdj [2, 1]).eval (LEQuery.oracleOf fun a b => decide (a ≤ b)) = false := by
  decide +kernel

/-! ## Adversary lower bound for checking -/

/-- `Asks oracle P p`: along the path of `p` selected by `oracle`, some query `.le a b`
with `P a b` is asked. -/
def Asks (oracle : {ι : Type} → LEQuery α ι → ι) (P : α → α → Prop) :
    FreeM (LEQuery α) β → Prop
  | .pure _ => False
  | .liftBind (.le a b) k => P a b ∨ Asks oracle P (k (oracle (.le a b)))

/-- Oracles agreeing off the `P`-pairs are indistinguishable on a path that avoids them. -/
theorem eval_eq_of_not_asks {P : α → α → Prop}
    {o o' : {ι : Type} → LEQuery α ι → ι}
    (h : ∀ a b, ¬ P a b → o (.le a b) = o' (.le a b)) :
    ∀ (p : FreeM (LEQuery α) β), ¬ Asks o P p → p.eval o = p.eval o'
  | .pure _, _ => rfl
  | .liftBind (.le a b) k, hp => by
    simp only [Asks, not_or] at hp
    show FreeM.eval o (k (o (.le a b))) = FreeM.eval o' (k (o' (.le a b)))
    rw [← h a b hp.1]
    exact eval_eq_of_not_asks h _ hp.2

/-- Counting: if the path asks a pair from each of the pairwise-disjoint classes `P i`,
`i ∈ K`, it makes at least `K.card` queries. -/
theorem card_le_countQueries {P : ℕ → α → α → Prop}
    (hP : ∀ i j a b, P i a b → P j a b → i = j)
    (o : {ι : Type} → LEQuery α ι → ι) :
    ∀ (p : FreeM (LEQuery α) β) (K : Finset ℕ),
      (∀ i ∈ K, Asks o (P i) p) → K.card ≤ p.countQueries o
  | .pure _, K, h => by
    have : K = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa [Asks] using h i hi
    simp [this]
  | .liftBind (.le a b) k, K, h => by
    classical
    have ih := card_le_countQueries hP o (k (o (.le a b))) (K.filter fun i => ¬ P i a b) (by
      intro i hi
      rw [Finset.mem_filter] at hi
      have := h i hi.1
      simpa [Asks, hi.2] using this)
    have hle : (K.filter fun i => P i a b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      exact hP i j a b (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have hsplit := Finset.card_filter_add_card_filter_not (s := K) (fun i => P i a b)
    show K.card ≤ 1 + (k (o (.le a b))).countQueries o
    omega

/-- Pairs `{i, i+1}`. -/
def adjPair (i : ℕ) (a b : ℕ) : Prop := (a = i ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i)

/-- The order obtained by pulling `≤` back along `σ`. -/
def pullLE (σ : ℕ → ℕ) (a b : ℕ) : Prop := σ a ≤ σ b

instance (σ : ℕ → ℕ) : DecidableRel (pullLE σ) := fun a b => inferInstanceAs (Decidable (σ a ≤ σ b))
instance (σ : ℕ → ℕ) : Std.Total (pullLE σ) := ⟨fun a b => le_total (σ a) (σ b)⟩
instance (σ : ℕ → ℕ) : IsTrans ℕ (pullLE σ) := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
theorem pullLE_antisymm {σ : ℕ → ℕ} (hσ : Function.Injective σ) : Std.Antisymm (pullLE σ) :=
  ⟨fun _ _ h₁ h₂ => hσ (le_antisymm h₁ h₂)⟩

theorem swap_le_iff (i a b : ℕ) (h : ¬ adjPair i a b) :
    Equiv.swap i (i + 1) a ≤ Equiv.swap i (i + 1) b ↔ a ≤ b := by
  simp only [adjPair, not_or, not_and] at h
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The oracle for the natural order on `ℕ`. -/
def natOracle : {ι : Type} → LEQuery ℕ ι → ι := LEQuery.oracleOf fun a b => decide (a ≤ b)

/-- The oracle for the order `pullLE σ`. -/
def pullOracle (σ : ℕ → ℕ) : {ι : Type} → LEQuery ℕ ι → ι :=
  LEQuery.oracleOf fun a b => decide (pullLE σ a b)

/-- Every correct checker must compare every adjacent pair of `List.range n`
under the natural order. -/
theorem IsCheck.asks_adjPair {check : List ℕ → FreeM (LEQuery ℕ) Bool} (hc : IsCheck check)
    (n i : ℕ) (hi : i + 1 < n) :
    Asks natOracle (adjPair i) (check (List.range n)) := by
  by_contra hna
  set σ : ℕ → ℕ := ⇑(Equiv.swap i (i + 1)) with hσ
  have hinj : Function.Injective σ := (Equiv.swap i (i + 1)).injective
  have := pullLE_antisymm hinj
  have h1 := hc.correct (List.range n) natOracle (· ≤ ·) (fun a b => by simp [natOracle])
  have h2 := hc.correct (List.range n) (pullOracle σ) (pullLE σ) (fun a b => by simp [pullOracle])
  have hagree : ∀ a b, ¬ adjPair i a b → natOracle (.le a b) = pullOracle σ (.le a b) := by
    intro a b hab
    simp only [natOracle, pullOracle, LEQuery.oracleOf_le]
    exact decide_eq_decide.2 (swap_le_iff i a b hab).symm
  have h3 := eval_eq_of_not_asks hagree _ hna
  rw [h1, h2] at h3
  have hsorted : (List.range n).Pairwise (pullLE σ) := by
    have h4 := (decide_eq_decide.1 h3.symm).2
    exact h4 List.pairwise_le_range
  rw [List.pairwise_iff_getElem] at hsorted
  have := hsorted i (i + 1) (by simp; omega) (by simp; omega) (by omega)
  simp [pullLE, hσ, Equiv.swap_apply_left, Equiv.swap_apply_right] at this

theorem IsCheck.lowerBound {check : List ℕ → FreeM (LEQuery ℕ) Bool} (hc : IsCheck check) :
    LowerBound check List.length (fun n => n - 1) := by
  intro n
  refine ⟨List.range n, by simp, natOracle, ?_⟩
  have := card_le_countQueries (P := adjPair) (fun i j a b hi hj => by
      simp only [adjPair] at hi hj; omega)
    natOracle (check (List.range n)) (Finset.range (n - 1))
    (fun i hi => hc.asks_adjPair n i (by simp at hi; omega))
  simpa using this

/-! ## The separation -/

/-- `checkAdj` is exactly optimal: the lower bound and upper bound coincide. -/
theorem check_tight {check : List ℕ → FreeM (LEQuery ℕ) Bool} (hc : IsCheck check) :
    IsCheck (checkAdj (α := ℕ)) ∧ LowerBound (checkAdj (α := ℕ)) List.length (fun n => n - 1) ∧
      UpperBound (checkAdj (α := ℕ)) List.length (fun n => n - 1) ∧
      LowerBound check List.length (fun n => n - 1) :=
  ⟨checkAdj_isCheck, checkAdj_isCheck.lowerBound, checkAdj_upperBound, hc.lowerBound⟩

/-- Every correct comparison sorter on `ℕ` needs at least `⌈log₂ n!⌉` comparisons. -/
theorem sort_lowerBound {sort : List ℕ → FreeM (LEQuery ℕ) (List ℕ)} (hs : IsSort sort) :
    LowerBound sort List.length (fun n => Nat.clog 2 n.factorial) :=
  hs.lowerBound_infinite

theorem two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.factorial_succ]
      calc 2 ^ (m + 1 - 1) = 2 ^ (m - 1) * 2 := by
            rw [← pow_succ]; congr 1; omega
        _ ≤ m.factorial * (m + 1) := Nat.mul_le_mul ih (by omega)
        _ = (m + 1) * m.factorial := Nat.mul_comm _ _

theorem clog_factorial_ge (n : ℕ) : n - 1 ≤ Nat.clog 2 n.factorial := by
  have h := (two_pow_pred_le_factorial n).trans (Nat.le_pow_clog Nat.one_lt_two n.factorial)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 h

/-- Sorting is asymptotically harder than checking: for every `c`, eventually
`c * (n - 1) ≤ ⌈log₂ n!⌉`. -/
theorem clog_factorial_growth (c : ℕ) :
    ∃ N, ∀ n ≥ N, c * (n - 1) ≤ Nat.clog 2 n.factorial := by
  set B := 2 ^ (c + 1) with hB
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  refine ⟨(c + 1) * B, fun n hn => ?_⟩
  have hBn : B ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hn
  have h1 : B ^ (n - B) ≤ n.factorial :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos B)) (Nat.factorial_mul_pow_sub_le_factorial hBn)
  have h2 : 2 ^ ((c + 1) * (n - B)) ≤ n.factorial := by
    rw [pow_mul]; exact h1
  have h3 : (c + 1) * (n - B) ≤ Nat.clog 2 n.factorial :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).1
      (h2.trans (Nat.le_pow_clog Nat.one_lt_two n.factorial))
  refine le_trans ?_ h3
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : (c + 1) * B + s - B = c * B + s := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [e]
  calc c * ((c + 1) * B + s - 1) ≤ c * ((c + 1) * B + s) := Nat.mul_le_mul_left c (Nat.sub_le _ _)
    _ = (c + 1) * (c * B) + c * s := by rw [Nat.mul_add, Nat.mul_left_comm]
    _ ≤ (c + 1) * (c * B) + (c + 1) * s :=
        Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.le_succ c)) _
    _ = (c + 1) * (c * B + s) := (Nat.mul_add _ _ _).symm

/-- **Sort vs check in the comparison model.** (Not a statement about `B₂` circuits.) -/
theorem sort_vs_check_comparison :
    (∀ check : List ℕ → FreeM (LEQuery ℕ) Bool, IsCheck check →
      LowerBound check List.length (fun n => n - 1)) ∧
    IsCheck (checkAdj (α := ℕ)) ∧
    UpperBound (checkAdj (α := ℕ)) List.length (fun n => n - 1) ∧
    (∀ sort : List ℕ → FreeM (LEQuery ℕ) (List ℕ), IsSort sort →
      LowerBound sort List.length (fun n => Nat.clog 2 n.factorial)) ∧
    (∀ c : ℕ, ∃ N, ∀ n ≥ N, c * (n - 1) ≤ Nat.clog 2 n.factorial) :=
  ⟨fun _ hc => hc.lowerBound, checkAdj_isCheck, checkAdj_upperBound,
    fun _ hs => hs.lowerBound_infinite, clog_factorial_growth⟩


end SortVsCheck.Restricted.Comparison
