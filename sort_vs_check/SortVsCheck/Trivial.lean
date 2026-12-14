module

public import SortVsCheck.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Card

/-!
# The trivial lower bound: a sorting circuit has at least `n * w` gates

Also: `val` is injective, the rank lemma, and uniqueness of the sorted rearrangement.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-! ## `val` -/

theorem val_lt : ∀ {w : ℕ} (b : Fin w → Bool), val b < 2 ^ w
  | 0, _ => by simp [val]
  | w + 1, b => by
    have := val_lt fun j : Fin w => b j.castSucc
    have := Bool.toNat_lt (b (Fin.last w))
    simp only [val, pow_succ]
    omega

theorem val_injective : ∀ {w : ℕ} {a b : Fin w → Bool}, val a = val b → a = b
  | 0, _, _, _ => funext fun j => j.elim0
  | w + 1, a, b, h => by
    simp only [val] at h
    have ha := Bool.toNat_lt (a (Fin.last w))
    have hb := Bool.toNat_lt (b (Fin.last w))
    have h1 : val (fun j : Fin w => a j.castSucc) = val (fun j : Fin w => b j.castSucc) := by
      omega
    have h2 : a (Fin.last w) = b (Fin.last w) := by
      have h3 : (a (Fin.last w)).toNat = (b (Fin.last w)).toNat := by omega
      revert h3
      generalize a (Fin.last w) = u
      generalize b (Fin.last w) = v
      cases u <;> cases v <;> simp
    funext j
    refine Fin.lastCases h2 (fun j => ?_) j
    exact congrFun (val_injective h1) j

theorem val_const_false : ∀ {w : ℕ}, val (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w + 1 => by simp [val, val_const_false (w := w)]

theorem val_const_lt_one {w : ℕ} (hw : w ≠ 0) (β : Bool) :
    val (fun _ : Fin w => β) < 1 ↔ β = false := by
  cases β
  · simp [val_const_false]
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw
    simp [val]

/-! ## `pos` is a bijection -/

theorem pos_eq {n w : ℕ} (i : Fin n) (j : Fin w) : pos i j = finProdFinEquiv (i, j) :=
  Fin.ext (by simp [pos, Nat.mul_comm, Nat.add_comm])

theorem pos_surjective {n w : ℕ} (p : Fin (n * w)) : ∃ i j, pos i j = p :=
  ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2, by
    rw [pos_eq]; exact finProdFinEquiv.apply_symm_apply p⟩

theorem pos_injective {n w : ℕ} {i i' : Fin n} {j j' : Fin w} (h : pos i j = pos i' j') :
    i = i' ∧ j = j' := by
  simpa [pos_eq] using h

/-- The input whose `i`-th key is `k i`. -/
def ofKeys {n w : ℕ} (k : Fin n → Fin w → Bool) : Fin (n * w) → Bool :=
  fun p => k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

@[simp] theorem ofKeys_pos {n w : ℕ} (k : Fin n → Fin w → Bool) (i : Fin n) (j : Fin w) :
    ofKeys k (pos i j) = k i j := by
  rw [pos_eq]; unfold ofKeys; rw [Equiv.symm_apply_apply]

@[simp] theorem key_ofKeys {n w : ℕ} (k : Fin n → Fin w → Bool) (i : Fin n) :
    key (ofKeys k) i = k i := by
  funext j; simp [key]

theorem ext_of_key {n w : ℕ} {y y' : Fin (n * w) → Bool} (h : ∀ i, key y i = key y' i) :
    y = y' := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  exact congrFun (h i) j

/-! ## Rank lemma and uniqueness -/

theorem rank_lemma {n w : ℕ} {x y : Fin (n * w) → Bool} (hr : Rearrangement x y)
    (hs : SortedKeys y) (v : ℕ) (i : Fin n) :
    val (key y i) < v ↔ (i : ℕ) < (Finset.univ.filter fun t : Fin n => val (key x t) < v).card := by
  obtain ⟨π, hπ⟩ := hr
  have hc : (Finset.univ.filter fun t : Fin n => val (key y t) < v).card =
      (Finset.univ.filter fun t : Fin n => val (key x t) < v).card :=
    Finset.card_equiv π fun t => by simp [hπ]
  rw [← hc]
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun t : Fin n => val (key y t) < v := by
      intro t ht
      simp only [Finset.mem_Iic] at ht
      simpa using lt_of_le_of_lt (hs t i ht) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun t : Fin n => val (key y t) < v) ⊆ Finset.Iio i := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_Iio]
      by_contra hti
      exact hn (lt_of_le_of_lt (hs i t (not_lt.mp hti)) ht)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem sorted_rearrangement_unique {n w : ℕ} {x y y' : Fin (n * w) → Bool}
    (hs : SortedKeys y) (hs' : SortedKeys y') (hr : Rearrangement x y)
    (hr' : Rearrangement x y') : y = y' := by
  refine ext_of_key fun i => val_injective ?_
  have h := fun v => (rank_lemma hr hs v i).trans (rank_lemma hr' hs' v i).symm
  have h1 := (h (val (key y i) + 1)).1 (Nat.lt_succ_self _)
  have h2 := (h (val (key y' i) + 1)).2 (Nat.lt_succ_self _)
  omega

theorem Sorts.eval_unique {σ σ' : Signature} {I : Interpretation σ Bool}
    {I' : Interpretation σ' Bool} {n w : ℕ} {C : Circuit σ (n * w) (n * w)}
    {C' : Circuit σ' (n * w) (n * w)} (h : Sorts I C) (h' : Sorts I' C') :
    C.eval I = C'.eval I' :=
  funext fun x => sorted_rearrangement_unique (h x).2 (h' x).2 (h x).1 (h' x).1

/-! ## The trivial lower bound -/

/-- Sorting an input whose keys are constant bit strings `b t`: output key `i` is all-one iff
`i` is at least the number of all-zero keys. -/
theorem sorted_const_keys {n w : ℕ} (b : Fin n → Bool) {y : Fin (n * w) → Bool}
    (hr : Rearrangement (ofKeys fun t _ => b t) y) (hs : SortedKeys y) (i : Fin n) (j : Fin w) :
    y (pos i j) = true ↔ (Finset.univ.filter fun t : Fin n => b t = false).card ≤ i := by
  have hw : w ≠ 0 := fun h => (h ▸ j).elim0
  have h := rank_lemma hr hs 1 i
  simp only [key_ofKeys, val_const_lt_one hw] at h
  obtain ⟨π, hπ⟩ := hr
  have hy : y (pos i j) = b (π i) := by
    have := congrFun (hπ i) j
    simpa [key] using this
  rw [hπ, key_ofKeys, val_const_lt_one hw] at h
  rw [hy, ← not_lt, ← h]
  simp

/-- Sorting an input all of whose keys equal `k` returns that input. -/
theorem sorted_same_keys {n w : ℕ} (k : Fin w → Bool) {y : Fin (n * w) → Bool}
    (hr : Rearrangement (ofKeys fun _ => k) y) (i : Fin n) (j : Fin w) : y (pos i j) = k j := by
  obtain ⟨π, hπ⟩ := hr
  simpa [key] using congrFun (hπ i) j

theorem Sorts.outputs_ne_input {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ}
    (hn : 2 ≤ n) {C : Circuit σ (n * w) (n * w)} (h : Sorts I C) (p m : Fin (n * w)) :
    C.outputs p ≠ .input m := by
  intro hp
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  obtain ⟨i0, j0, rfl⟩ := pos_surjective m
  have he : ∀ x, C.eval I x (pos i j) = x (pos i0 j0) := fun x => by
    change C.program.trace I x (C.outputs (pos i j)) = _
    rw [hp, Program.trace_input]
  have key : ∀ b : Fin n → Bool,
      b i0 = true ↔ (Finset.univ.filter fun t : Fin n => b t = false).card ≤ i := fun b => by
    rw [← sorted_const_keys b (h _).1 (h _).2 i j, he]
    simp
  have h1 := key fun t => decide (t ≠ i0)
  have h2 := key fun t => decide (t = i0)
  simp [Finset.filter_eq', Finset.filter_ne'] at h1 h2
  omega

theorem Sorts.outputs_injective {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ}
    {C : Circuit σ (n * w) (n * w)} (h : Sorts I C) : Function.Injective C.outputs := by
  intro p q hpq
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  obtain ⟨i', j', rfl⟩ := pos_surjective q
  have he : ∀ x, C.eval I x (pos i j) = C.eval I x (pos i' j') := fun x => by
    change C.program.trace I x (C.outputs (pos i j)) = C.program.trace I x (C.outputs (pos i' j'))
    rw [hpq]
  have key : ∀ b : Fin n → Bool,
      (Finset.univ.filter fun t : Fin n => b t = false).card ≤ i ↔
        (Finset.univ.filter fun t : Fin n => b t = false).card ≤ i' := fun b => by
    rw [← sorted_const_keys b (h _).1 (h _).2 i j, ← sorted_const_keys b (h _).1 (h _).2 i' j', he]
  have hIic : ∀ a : Fin n, (Finset.univ.filter fun t : Fin n => decide (a < t) = false).card
      = a + 1 := fun a => by
    rw [← Fin.card_Iic]; congr 1; ext t; simp
  have h1 := key fun t => decide (i < t)
  have h2 := key fun t => decide (i' < t)
  rw [hIic] at h1 h2
  have hi : i = i' := Fin.ext (by omega)
  subst hi
  have h3 := he (ofKeys fun _ t => decide (t = j))
  rw [sorted_same_keys _ (h _).1, sorted_same_keys _ (h _).1] at h3
  have hj : j' = j := by simpa using h3
  rw [hj]

/-- **Trivial lower bound.** Over any basis, a circuit sorting `n ≥ 2` keys of `w` bits has at
least `n * w` gates: its outputs are pairwise distinct gate wires. -/
theorem Sorts.size_ge {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ} (hn : 2 ≤ n)
    {C : Circuit σ (n * w) (n * w)} (h : Sorts I C) : n * w ≤ C.size := by
  have hg : ∀ p, ∃ g, C.outputs p = .gate g := fun p => by
    cases hp : C.outputs p with
    | input m => exact absurd hp (h.outputs_ne_input hn p m)
    | gate g => exact ⟨g, rfl⟩
  choose g hg using hg
  have hinj : Function.Injective g := fun p q hpq =>
    h.outputs_injective (by rw [hg p, hg q, hpq])
  simpa using Fintype.card_le_of_injective g hinj

end SortVsCheck
