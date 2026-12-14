module

public import SortVsCheck.Threshold52
public import SortVsCheck.FineGrained
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith

/-!
# Feebly one-way linear permutations in `B₂`

Two explicit families of linear permutations of `{0,1}^n` with a machine-checked gap between
the circuit size of the function and of its inverse. Basis: full binary basis `B₂`
(`SortVsCheck.B2`), size = number of gates, worst-case inversion.

## Family 1 (`fwd n`): ratio `3/2`

* `y_k = x_k ⊕ x_{k+1}` for `k < n - 1`,
* `y_{n-1} = x₀ ⊕ x_{n/2} ⊕ x_{n-1}`.

Inverse (`inv n`): `x_k = y_{n-1} ⊕ (y₀ ⊕ … ⊕ y_{n/2-1}) ⊕ (y_k ⊕ … ⊕ y_{n-2})`.

* `exists_forward`: at most `n + 1` gates compute `fwd n`;
* `inverse_size_ge`: every circuit `G` with `G (fwd n x) = x` for all `x` has at least
  `2n - ⌊n/2⌋ - 3` gates;
* `feebly_gap`: for `n ≥ 9` the inverse is strictly more expensive, and `2·|G| ≥ 3n - 6`.

Not formalised: the inverse has a circuit with `n - 1 + ⌊n/2⌋` gates (compute `x_{n-1}` with
`⌊n/2⌋` XORs, then `x_k = x_{k+1} ⊕ y_k`), so for this family `3/2` is the true ratio.

## Family 2 (`spider n d`): ratio tending to `2`

Root `0`; the vertices `1 … n-1` are cut into legs of length `d`; `y_v = x_v ⊕ x_{parent v}`,
and `y_0 = x_0 ⊕ ⨁_legs (x_0 ⊕ x_{end of leg})`.

* `exists_spider_forward`: at most `n + 1 + 2⌊(n-2)/d⌋` gates;
* `spider_inverse_size_ge`: every inverter has at least `2n - d - 3` gates;
* `spider_gap_sqrt` (`d = ⌊√n⌋`): forward `≤ n + 2√n + 5`, inverse `≥ 2n - √n - 3`;
* `feebly_ratio_two`: for `n ≥ (5k+13)²`, `(2k-1)·|F| ≤ k·|G|`.

## `OneWaySecure` format

* `spider_isOneWay_worstCase`: `IsOneWay` with `ε = 1 - 2⁻ⁿ` (worst case only);
* `fwd_not_oneWay_half`: an attacker with `n - 1` gates inverts `fwd n` on half of the inputs,
  so there is no average-case security at any `ε < 1/2`.

## Technique

Class counting (`SortVsCheck.N`, technique T1 of `ATTEMPTS.md`). The rows of the inverse
matrix form a `Chain`: all rows contain an anchor column, and for every other column `c` two
rows differ exactly in `c`. Fixing `y_c := 0` therefore merges two output classes. While all
rows have at least three ones, the first non-trivial gate of the circuit (a function of two
inputs, one of which is not the anchor) is a third class, different from both, and it becomes
trivial under the same restriction: two classes per fixed variable (`drop_two`). When rows get
light we still lose one class per fixed variable (`drop_one`). Result (`chain_bound`):
`n - 1 + k` classes if all rows have at least `k + 2` ones.
-/

@[expose] public section

namespace SortVsCheck.Feebly
open Cslib.Circuits

/-! ## The function -/

/-- The forward map: `y_k = x_k ⊕ x_{k+1}` for `k < n - 1`, and
`y_{n-1} = x₀ ⊕ x_{n/2} ⊕ x_{n-1}`. -/
def fwd (n : ℕ) (x : Fin n → Bool) : Fin n → Bool := fun k =>
  if h : k.val + 1 < n then xor (x k) (x ⟨k.val + 1, h⟩)
  else xor (xor (x ⟨0, k.pos⟩) (x ⟨n / 2, by have := k.isLt; omega⟩)) (x k)

/-- Row `k` of the inverse matrix: column `j` is set iff `j = n - 1`, or exactly one of
`j < n / 2`, `k ≤ j` holds. -/
def row (n : ℕ) (k : Fin n) : Fin n → Bool := fun j =>
  decide (j.val + 1 = n) || (decide (j.val < n / 2) != decide (k.val ≤ j.val))

/-- A bit as an element of `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The linear form over `GF(2)` with coefficient vector `a`: the XOR of the `y j` with
`a j = true`. -/
def lin {n : ℕ} (a : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun y => decide (∑ j, bz (a j && y j) = 1)

/-- The inverse map: output `k` is the linear form given by `row n k`. -/
def inv (n : ℕ) (y : Fin n → Bool) : Fin n → Bool := fun k => lin (row n k) y

/-! ### Tests on small cases -/

example : ∀ x : Fin 2 → Bool, fwd 2 x = ![xor (x 0) (x 1), x 0] := by decide
example : ∀ x : Fin 3 → Bool,
    fwd 3 x = ![xor (x 0) (x 1), xor (x 1) (x 2), xor (xor (x 0) (x 1)) (x 2)] := by decide
example : ∀ x : Fin 2 → Bool, inv 2 (fwd 2 x) = x := by decide
example : ∀ y : Fin 2 → Bool, fwd 2 (inv 2 y) = y := by decide
example : ∀ x : Fin 3 → Bool, inv 3 (fwd 3 x) = x := by decide
example : ∀ y : Fin 3 → Bool, fwd 3 (inv 3 y) = y := by decide
example : ∀ y : Fin 3 → Bool,
    inv 3 y = ![xor (y 1) (y 2), xor (xor (y 0) (y 1)) (y 2), xor (y 0) (y 2)] := by decide

open scoped Classical

/-! ## Linear forms -/

theorem z2_xor (s t : ZMod 2) :
    decide (s + t = 1) = xor (decide (s = 1)) (decide (t = 1)) := by
  revert s t; decide

theorem bz_xor_and (p q r : Bool) : bz (xor p q && r) = bz (p && r) + bz (q && r) := by
  cases p <;> cases q <;> cases r <;> decide

theorem bz_and_xor (p q r : Bool) : bz (p && xor q r) = bz (p && q) + bz (p && r) := by
  cases p <;> cases q <;> cases r <;> decide

theorem lin_xor {n : ℕ} (a b : Fin n → Bool) (y : Fin n → Bool) :
    lin (fun j => xor (a j) (b j)) y = xor (lin a y) (lin b y) := by
  unfold lin
  rw [← z2_xor, ← Finset.sum_add_distrib]
  simp only [bz_xor_and]

theorem lin_xor_right {n : ℕ} (a : Fin n → Bool) (y z : Fin n → Bool) :
    lin a (fun j => xor (y j) (z j)) = xor (lin a y) (lin a z) := by
  unfold lin
  rw [← z2_xor, ← Finset.sum_add_distrib]
  simp only [bz_and_xor]

theorem bz_true_eq : decide (bz true = 1) = true := by decide
theorem bz_false_eq : decide (bz false = 1) = false := by decide

theorem decide_bz (b : Bool) : decide (bz b = 1) = b := by cases b <;> decide

@[simp] theorem lin_zero {n : ℕ} (a : Fin n → Bool) : lin a (fun _ => false) = false := by
  simp [lin, bz]

/-- Value at a unit vector. -/
@[simp] theorem lin_single {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    lin a (fun j => decide (j = i)) = a i := by
  unfold lin
  have h : ∀ j, bz (a j && decide (j = i)) = if j = i then bz (a i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, bz]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact decide_bz _

/-- The linear form of a unit vector is a projection. -/
@[simp] theorem lin_unit {n : ℕ} (i : Fin n) (y : Fin n → Bool) :
    lin (fun j => decide (j = i)) y = y i := by
  unfold lin
  have h : ∀ j, bz (decide (j = i) && y j) = if j = i then bz (y i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, bz]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact decide_bz _

theorem lin_injective {n : ℕ} {a b : Fin n → Bool} (h : lin a = lin b) : a = b := by
  funext i
  have := congrFun h (fun j => decide (j = i))
  simpa using this

theorem norm_lin {n : ℕ} (a : Fin n → Bool) : norm (lin a) = lin a := by
  unfold norm; simp

theorem norm_lin_inj {n : ℕ} {a b : Fin n → Bool} (h : norm (lin a) = norm (lin b)) : a = b := by
  rw [norm_lin, norm_lin] at h
  exact lin_injective h

/-- A linear form with at least two variables is not a constant or a (negated) input. -/
theorem not_triv_lin {n : ℕ} {a : Fin n → Bool} (h : 2 ≤ weight a) : ¬Triv (lin a) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (show 1 < _ from h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rintro (⟨b, hb⟩ | ⟨k, b, hb⟩)
  · have h0 := congrFun hb (fun _ => false)
    have h1 := congrFun hb (fun t => decide (t = i))
    simp only [lin_zero, lin_single] at h0 h1
    rw [hi, ← h0] at h1
    exact Bool.noConfusion h1
  · have h0 := congrFun hb (fun _ => false)
    have h1 := congrFun hb (fun t => decide (t = i))
    have h2 := congrFun hb (fun t => decide (t = j))
    simp only [lin_zero, lin_single, Bool.xor_false] at h0 h1 h2
    subst h0
    rw [hi] at h1
    rw [hj] at h2
    simp only [Bool.false_xor, true_eq_decide_iff] at h1 h2
    exact hij (h1.symm.trans h2)

/-- A linear form with at least three variables is not, even up to complement, a function of
two inputs. -/
theorem lin_ne_two_var {n : ℕ} {a : Fin n → Bool} (h : 3 ≤ weight a) (x y : Fin n)
    (G : Bool → Bool → Bool) : norm (fun z : Fin n → Bool => G (z x) (z y)) ≠ norm (lin a) := by
  obtain ⟨i, hi, hixy⟩ : ∃ i ∈ Finset.univ.filter (fun i => a i = true), i ∉ ({x, y} : Finset _) :=
    Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.card_le_two (a := x) (b := y)) (show 2 < _ from h))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hixy
  have hx : decide (x = i) = false := by simpa using fun e => hixy.1 e.symm
  have hy : decide (y = i) = false := by simpa using fun e => hixy.2 e.symm
  intro e
  rcases norm_eq_cases e with e | e
  · have h0 := congrFun e (fun _ => false)
    have h1 := congrFun e (fun t => decide (t = i))
    simp only [lin_zero, lin_single, hx, hy, hi] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  · have h0 := congrFun e (fun _ => false)
    have h1 := congrFun e (fun t => decide (t = i))
    simp only [lin_zero, lin_single, hx, hy, hi] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1

/-- Fixing variable `c` to `0` in a linear form deletes column `c`. -/
theorem rs_lin {n : ℕ} (c : Fin (n + 1)) (a : Fin (n + 1) → Bool) :
    rs c false (lin a) = lin (fun j => a (c.succAbove j)) := by
  funext w
  simp only [rs, lin]
  rw [Fin.sum_univ_succAbove _ c]
  simp [bz]

theorem weight_succAbove {n : ℕ} (c : Fin (n + 1)) (a : Fin (n + 1) → Bool) :
    weight a ≤ weight (fun j => a (c.succAbove j)) + 1 := by
  have e : ins c (a c) (fun j => a (c.succAbove j)) = a := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove c i with rfl | ⟨j, rfl⟩ <;> simp
  have := weight_ins c (a c) (fun j => a (c.succAbove j))
  rw [e] at this
  rw [this]
  split <;> omega

/-! ## Class counting: dropping one or two classes -/

/-- If two classes `a ≠ b` of the family become equal after a restriction, one class dies. -/
theorem drop_one {n : ℕ} {S : Finset (BF (n + 1))} (x : Fin (n + 1)) (c : Bool)
    {a b : BF (n + 1)} (ha : IsWire S a) (hb : b ∈ S) (hbT : ¬Triv b)
    (hab : norm a ≠ norm b) (hm : norm (rs x c a) = norm (rs x c b)) :
    N (S.image (rs x c)) + 1 ≤ N S := by
  set A := (S.image norm).filter (fun f => ¬Triv f) with hA
  have memA : ∀ f ∈ S, ¬Triv f → norm f ∈ A := fun f hf hT => by
    simp only [hA, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
  have h1 : norm b ∈ A := memA b hb hbT
  have sub : ((S.image (rs x c)).image norm).filter (fun f => ¬Triv f) ⊆
      (A.erase (norm b)).image (fun f => norm (rs x c f)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hzT⟩ := hz
    have hfT : ¬Triv f := fun h => hzT (triv_norm.2 (triv_rs x c h))
    by_cases e2 : norm f = norm b
    · have hz' : norm (rs x c f) = norm (rs x c a) := by rw [rs_congr x c e2, hm]
      have haT : ¬Triv a := fun h => hzT (by rw [hz']; exact triv_norm.2 (triv_rs x c h))
      have haS : a ∈ S := ha.resolve_left fun h => haT (atom_triv h)
      exact Finset.mem_image.2 ⟨norm a, Finset.mem_erase.2 ⟨hab, memA a haS haT⟩,
        by rw [norm_rs_norm, hz']⟩
    · exact Finset.mem_image.2 ⟨norm f, Finset.mem_erase.2 ⟨e2, memA f hf hfT⟩,
        norm_rs_norm x c f⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  have c1 := Finset.card_erase_add_one h1
  change ((((S.image (rs x c)).image norm).filter (fun f => ¬Triv f)).card) + 1 ≤ A.card
  omega

/-- If moreover a third class `g` becomes trivial, two classes die. -/
theorem drop_two {n : ℕ} {S : Finset (BF (n + 1))} (x : Fin (n + 1)) (c : Bool)
    {g a b : BF (n + 1)} (hg : g ∈ S) (hgT : ¬Triv g) (ha : IsWire S a) (hb : b ∈ S)
    (hbT : ¬Triv b) (hga : norm g ≠ norm a) (hgb : norm g ≠ norm b) (hab : norm a ≠ norm b)
    (tg : Triv (rs x c g)) (hm : norm (rs x c a) = norm (rs x c b)) :
    N (S.image (rs x c)) + 2 ≤ N S := by
  set A := (S.image norm).filter (fun f => ¬Triv f) with hA
  have memA : ∀ f ∈ S, ¬Triv f → norm f ∈ A := fun f hf hT => by
    simp only [hA, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
  have h1 : norm g ∈ A := memA g hg hgT
  have h2 : norm b ∈ A.erase (norm g) := Finset.mem_erase.2 ⟨hgb.symm, memA b hb hbT⟩
  have sub : ((S.image (rs x c)).image norm).filter (fun f => ¬Triv f) ⊆
      ((A.erase (norm g)).erase (norm b)).image (fun f => norm (rs x c f)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hzT⟩ := hz
    have hfT : ¬Triv f := fun h => hzT (triv_norm.2 (triv_rs x c h))
    by_cases e1 : norm f = norm g
    · exact absurd (triv_norm.2 ((triv_congr (rs_congr x c e1)).2 tg)) hzT
    by_cases e2 : norm f = norm b
    · have hz' : norm (rs x c f) = norm (rs x c a) := by rw [rs_congr x c e2, hm]
      have haT : ¬Triv a := fun h => hzT (by rw [hz']; exact triv_norm.2 (triv_rs x c h))
      have haS : a ∈ S := ha.resolve_left fun h => haT (atom_triv h)
      exact Finset.mem_image.2 ⟨norm a, Finset.mem_erase.2 ⟨hab,
        Finset.mem_erase.2 ⟨hga.symm, memA a haS haT⟩⟩, by rw [norm_rs_norm, hz']⟩
    · exact Finset.mem_image.2 ⟨norm f, Finset.mem_erase.2 ⟨e2,
        Finset.mem_erase.2 ⟨e1, memA f hf hfT⟩⟩, norm_rs_norm x c f⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  have c1 := Finset.card_erase_add_one h1
  have c2 := Finset.card_erase_add_one h2
  change ((((S.image (rs x c)).image norm).filter (fun f => ¬Triv f)).card) + 2 ≤ A.card
  omega

/-! ## Chains of linear forms -/

/-- A straight-line family `S` computes a *chain* `T` of linear forms with anchor `z`:
every form of `T` contains the variable `z`, and for every other variable `c` two different
forms of `T` agree outside `c`. -/
structure Chain {n : ℕ} (S : Finset (BF n)) (T : Finset (Fin n → Bool)) (z : Fin n) : Prop where
  sl : SL S
  wire : ∀ a ∈ T, IsWire S (lin a)
  top : ∀ a ∈ T, a z = true
  pair : ∀ c, c ≠ z → ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ∀ j, j ≠ c → a j = b j

theorem Chain.pair' {n : ℕ} {S : Finset (BF n)} {T : Finset (Fin n → Bool)} {z : Fin n}
    (h : Chain S T z) {c : Fin n} (hc : c ≠ z) :
    ∃ a ∈ T, ∃ b ∈ T, a c = false ∧ b c = true ∧ ∀ j, j ≠ c → a j = b j := by
  obtain ⟨a, ha, b, hb, hab, hag⟩ := h.pair c hc
  have hne : a c ≠ b c := fun e => hab (funext fun j => by
    by_cases hj : j = c
    · rw [hj, e]
    · exact hag j hj)
  cases hac : a c <;> cases hbc : b c
  · exact absurd (hac.trans hbc.symm) hne
  · exact ⟨a, ha, b, hb, hac, hbc, hag⟩
  · exact ⟨b, hb, a, ha, hbc, hac, fun j hj => (hag j hj).symm⟩
  · exact absurd (hac.trans hbc.symm) hne

/-- Fixing a non-anchor variable to `0` gives a chain again; weights drop by at most one. -/
theorem Chain.restrict {n : ℕ} {S : Finset (BF (n + 1))} {T : Finset (Fin (n + 1) → Bool)}
    {z : Fin (n + 1)} (h : Chain S T z) {c : Fin (n + 1)} (hc : c ≠ z) :
    ∃ z', Chain (S.image (rs c false)) (T.image fun a j => a (c.succAbove j)) z' := by
  obtain ⟨z', hz'⟩ := Fin.exists_succAbove_eq (Ne.symm hc)
  refine ⟨z', sl_rs c false h.sl, ?_, ?_, ?_⟩
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    rw [← rs_lin]
    exact isWire_rs c false (h.wire a ha)
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    change a (c.succAbove z') = true
    rw [hz']
    exact h.top a ha
  · intro c' hc'
    have hne : c.succAbove c' ≠ z := fun e => hc' (Fin.succAbove_right_injective (e.trans hz'.symm))
    obtain ⟨a, ha, b, hb, hab, hag⟩ := h.pair _ hne
    refine ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, ?_, ?_⟩
    · intro e
      apply hab
      funext j
      by_cases hj : j = c.succAbove c'
      · rw [hj]; exact congrFun e c'
      · exact hag j hj
    · intro j hj
      exact hag _ fun e => hj (Fin.succAbove_right_injective e)

/-- One class per non-anchor variable: a chain on `n` variables needs `n - 1` classes. -/
theorem chain_bound_one : ∀ (n : ℕ) (S : Finset (BF n)) (T : Finset (Fin n → Bool)) (z : Fin n),
    Chain S T z → n - 1 ≤ N S
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | n + 2, S, T, z, h => by
    obtain ⟨c, hc⟩ := exists_ne z
    obtain ⟨a, ha, b, hb, hac, hbc, hag⟩ := h.pair' hc
    have hbw : 2 ≤ weight b :=
      Finset.one_lt_card.2 ⟨z, by simp [h.top b hb], c, by simp [hbc], Ne.symm hc⟩
    have hbT : ¬Triv (lin b) := not_triv_lin hbw
    have hbS : lin b ∈ S := (h.wire b hb).resolve_left fun h' => hbT (atom_triv h')
    have hab : norm (lin a) ≠ norm (lin b) := fun e => by
      have := norm_lin_inj e
      rw [this, hbc] at hac
      exact Bool.noConfusion hac
    have hm : norm (rs c false (lin a)) = norm (rs c false (lin b)) := by
      rw [rs_lin, rs_lin]
      congr 2
      funext j
      exact hag _ (Fin.succAbove_ne c j)
    have hstep := drop_one c false (h.wire a ha) hbS hbT hab hm
    obtain ⟨z', h'⟩ := h.restrict hc
    have ih := chain_bound_one (n + 1) _ _ z' h'
    omega

/-- **Main counting lemma.** A chain on `n` variables all of whose forms have at least `k + 2`
variables needs `n - 1 + k` classes (for `k ≤ n - 1`). -/
theorem chain_bound : ∀ (n k w : ℕ) (S : Finset (BF n)) (T : Finset (Fin n → Bool)) (z : Fin n),
    Chain S T z → (∀ a ∈ T, w ≤ weight a) → k ≤ n - 1 → k + 2 ≤ w → n - 1 + k ≤ N S
  | n, 0, _, S, T, z, h, _, _, _ => chain_bound_one n S T z h
  | 0, k + 1, _, _, _, _, _, _, hk, _ => by omega
  | 1, k + 1, _, _, _, _, _, _, hk, _ => by omega
  | n + 2, k + 1, w, S, T, z, h, hw, hk, hkw => by
    -- some target is a non-trivial member of `S`
    obtain ⟨c0, hc0⟩ := exists_ne z
    obtain ⟨a0, ha0, -⟩ := h.pair c0 hc0
    have ha0T : ¬Triv (lin a0) := not_triv_lin (by have := hw a0 ha0; omega)
    have ha0S : lin a0 ∈ S := (h.wire a0 ha0).resolve_left fun h' => ha0T (atom_triv h')
    -- the first non-trivial gate is a function of two inputs
    obtain ⟨S0, op0, u0, v0, -, hu0, hv0, hall0, hg, hgT⟩ :=
      sl_first h.sl (fun f => ¬Triv f) ⟨_, ha0S, ha0T⟩
    have tw : ∀ t, IsWire S0 t → Triv t := by
      rintro t (ht | ht)
      · exact atom_triv ht
      · exact not_not.1 (hall0 t ht)
    obtain ⟨x, y, G, hxy, hgeq⟩ := two_var op0 (tw _ hu0) (tw _ hv0) hgT
    rw [hgeq] at hg hgT
    -- restricting a non-anchor input `c` of that gate kills two classes
    have key : ∀ (c o : Fin (n + 2)) (G : Bool → Bool → Bool), c ≠ o → c ≠ z →
        (fun t : Fin (n + 2) → Bool => G (t c) (t o)) ∈ S →
        ¬Triv (fun t : Fin (n + 2) → Bool => G (t c) (t o)) → n + 2 - 1 + (k + 1) ≤ N S := by
      intro c o G hco hc hg hgT
      obtain ⟨a, ha, b, hb, hac, hbc, hag⟩ := h.pair' hc
      have hbT : ¬Triv (lin b) := not_triv_lin (by have := hw b hb; omega)
      have hbS : lin b ∈ S := (h.wire b hb).resolve_left fun h' => hbT (atom_triv h')
      have hab : norm (lin a) ≠ norm (lin b) := fun e => by
        have := norm_lin_inj e
        rw [this, hbc] at hac
        exact Bool.noConfusion hac
      have hm : norm (rs c false (lin a)) = norm (rs c false (lin b)) := by
        rw [rs_lin, rs_lin]
        congr 2
        funext j
        exact hag _ (Fin.succAbove_ne c j)
      have tg : Triv (rs c false (fun t : Fin (n + 2) → Bool => G (t c) (t o))) := by
        obtain ⟨j, hj⟩ := (Fin.eq_self_or_eq_succAbove c o).resolve_left (Ne.symm hco)
        have e : rs c false (fun t : Fin (n + 2) → Bool => G (t c) (t o)) =
            fun t => G false ((fun t => t j) t) := by
          funext t; simp [rs, hj]
        rw [e]
        exact triv_comp (G false) (triv_proj j)
      have hstep := drop_two c false hg hgT (h.wire a ha) hbS hbT
        (lin_ne_two_var (by have := hw a ha; omega) c o G)
        (lin_ne_two_var (by have := hw b hb; omega) c o G) hab tg hm
      obtain ⟨z', h'⟩ := h.restrict hc
      have hw' : ∀ a' ∈ T.image (fun (a : Fin (n + 2) → Bool) j => a (c.succAbove j)),
          w - 1 ≤ weight a' := by
        intro a' ha'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
        have h1 := hw a ha
        have h2 := weight_succAbove c a
        omega
      have ih := chain_bound (n + 1) k (w - 1) _ _ z' h' hw' (by omega) (by omega)
      omega
    by_cases hxz : x = z
    · exact key y x (fun p q => G q p) hxy.symm (fun e => hxy (hxz.trans e.symm)) hg hgT
    · exact key x y G hxy hxz hg hgT

/-! ## `fwd` and `inv` are mutually inverse -/

theorem fwd_inv (n : ℕ) (y : Fin n → Bool) : fwd n (inv n y) = y := by
  funext k
  unfold fwd
  split
  · rename_i h
    simp only [inv]
    rw [← lin_xor]
    have e : (fun j => xor (row n k j) (row n ⟨k.val + 1, h⟩ j)) = fun j => decide (j = k) := by
      funext j
      simp only [row]
      by_cases hjk : j = k
      · subst hjk
        have h1 : decide (j.val + 1 = n) = false := by simp; omega
        have h2 : decide (j.val ≤ j.val) = true := by simp
        have h3 : decide (j.val + 1 ≤ j.val) = false := by simp
        rw [h1, h2, h3]
        cases decide (j.val < n / 2) <;> simp
      · have hv : j.val ≠ k.val := fun e => hjk (Fin.ext e)
        have h1 : decide (k.val + 1 ≤ j.val) = decide (k.val ≤ j.val) := by
          rw [decide_eq_decide]; omega
        rw [h1]
        simp [hjk]
    rw [e, lin_unit]
  · rename_i h
    have hk : k.val + 1 = n := by have := k.isLt; omega
    simp only [inv]
    rw [← lin_xor, ← lin_xor]
    have e : (fun j => xor (xor (row n ⟨0, k.pos⟩ j) (row n ⟨n / 2, by omega⟩ j)) (row n k j)) =
        fun j => decide (j = k) := by
      funext j
      simp only [row]
      have h0 : decide (0 ≤ j.val) = true := by simp
      have hm : decide (n / 2 ≤ j.val) = !decide (j.val < n / 2) := by
        rw [← decide_not, decide_eq_decide]; omega
      rw [h0, hm]
      by_cases hjk : j = k
      · subst hjk
        have h1 : decide (j.val + 1 = n) = true := by simp [hk]
        rw [h1]
        simp
      · have hv : j.val ≠ k.val := fun e => hjk (Fin.ext e)
        have hj := j.isLt
        have h1 : decide (j.val + 1 = n) = false := by simp; omega
        have h2 : decide (k.val ≤ j.val) = false := by simp; omega
        rw [h1, h2]
        cases decide (j.val < n / 2) <;> simp [hjk]
    rw [e, lin_unit]

theorem fwd_surjective (n : ℕ) : Function.Surjective (fwd n) := fun y => ⟨inv n y, fwd_inv n y⟩

theorem fwd_injective (n : ℕ) : Function.Injective (fwd n) :=
  Finite.injective_iff_surjective.2 (fwd_surjective n)

theorem inv_fwd (n : ℕ) (x : Fin n → Bool) : inv n (fwd n x) = x :=
  fwd_injective n (fwd_inv n _)

/-- `fwd n` is a permutation of `{0,1}^n` with inverse `inv n`. -/
def fwdEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := fwd n
  invFun := inv n
  left_inv := inv_fwd n
  right_inv := fwd_inv n

/-! ## Forward upper bound: `n + 1` gates -/

theorem fwd_synth (n : ℕ) :
    Synthesis B2 (inputs n) (Set.range fun (k : Fin n) (x : Fin n → Bool) => fwd n x k) (n + 1) := by
  have hin : ∀ i : Fin n, (fun x : Fin n → Bool => x i) ∈ inputs (U := Bool) n := fun i => ⟨i, rfl⟩
  have h := Synthesis.family (I := B2) (s := inputs n)
    (fun (k : Fin n) (x : Fin n → Bool) => fwd n x k)
    (fun k => 1 + if k.val + 1 = n then 1 else 0) (fun k => by
      by_cases hk : k.val + 1 < n
      · have e : (fun x : Fin n → Bool => fwd n x k) = fun x => xor (x k) (x ⟨k.val + 1, hk⟩) := by
          funext x; simp [fwd, hk]
        rw [e]
        exact ((Synthesis.of_mem (hin k)).full_binary (Synthesis.of_mem (hin _)) xor).mono
          subset_rfl subset_rfl (by omega)
      · have e : (fun x : Fin n → Bool => fwd n x k) = fun x =>
            xor (xor (x ⟨0, k.pos⟩) (x ⟨n / 2, by have := k.isLt; omega⟩)) (x k) := by
          funext x; simp [fwd, hk]
        rw [e]
        have hk' : k.val + 1 = n := by have := k.isLt; omega
        exact (((Synthesis.of_mem (hin _)).full_binary (Synthesis.of_mem (hin _)) xor).full_binary
          (Synthesis.of_mem (hin k)) xor).mono subset_rfl subset_rfl (by simp [hk']))
  refine h.mono subset_rfl subset_rfl ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ _k : Fin n, 1 = n := by simp
  have h2 : ∑ k : Fin n, (if k.val + 1 = n then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  omega

/-- **Forward upper bound.** `fwd n` has a `B₂` circuit with at most `n + 1` gates. -/
theorem exists_forward (n : ℕ) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = fwd n x) ∧ F.size ≤ n + 1 := by
  obtain ⟨F, hF, hs⟩ := (fwd_synth n).exists_circuit_outputs
  exact ⟨F, fun x => hF x, hs⟩

/-! ## Inverse lower bound -/

theorem row_top {n : ℕ} (k z : Fin n) (hz : z.val + 1 = n) : row n k z = true := by
  simp [row, hz]

/-- Every row of the inverse matrix has at least `⌈n/2⌉` ones. -/
theorem weight_row {n : ℕ} (k : Fin n) : n - n / 2 ≤ weight (row n k) := by
  have hn := k.isLt
  unfold weight
  by_cases hk : k.val ≤ n / 2
  · have hsub : Finset.Ici (⟨n / 2, by omega⟩ : Fin n) ⊆
        Finset.univ.filter fun j => row n k j = true := by
      intro j hj
      have hj0 := Finset.mem_Ici.1 hj
      have hj' : n / 2 ≤ j.val := hj0
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [row]
      have h1 : decide (j.val < n / 2) = false := by simp; omega
      have h2 : decide (k.val ≤ j.val) = true := by simp; omega
      rw [h1, h2]; simp
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    exact this
  · let z : Fin n := ⟨n - 1, by omega⟩
    have hsub : insert z (Finset.Iio (⟨n / 2, by omega⟩ : Fin n)) ⊆
        Finset.univ.filter fun j => row n k j = true := by
      intro j hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact row_top k z (by simp [z]; omega)
      · have hj0 := Finset.mem_Iio.1 hj
        have hj' : j.val < n / 2 := hj0
        simp only [row]
        have h1 : decide (j.val < n / 2) = true := by simp; omega
        have h2 : decide (k.val ≤ j.val) = false := by simp; omega
        rw [h1, h2]; simp
    have hz : z ∉ Finset.Iio (⟨n / 2, by omega⟩ : Fin n) := by
      intro h
      have h0 := Finset.mem_Iio.1 h
      have : z.val < n / 2 := h0
      simp only [z] at this
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hz, Fin.card_Iio] at this
    simp only at this
    omega

/-- The gate functions of an inverting circuit form a chain. -/
theorem chain_of_inverter {n : ℕ} (G : Circuit (fullSignature 2 Bool) n n)
    (h : ∀ x, G.eval B2 (fwd n x) = x) (z : Fin n) (hz : z.val + 1 = n) :
    Chain (gateSet G.program B2) (Finset.univ.image (row n)) z := by
  have hE : ∀ y, G.eval B2 y = inv n y := fun y => by
    have := h (inv n y)
    rwa [fwd_inv] at this
  refine ⟨sl_gateSet _ _ (fanInAtMost_two_full _), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    have e : lin (row n k) = G.program.wireFunction B2 (G.outputs k) := by
      funext y
      exact (congrFun (hE y) k).symm
    rw [e]
    exact isWire_wireFunction _ _ _
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact row_top k z hz
  · intro c hc
    have hcv : c.val ≠ z.val := fun e => hc (Fin.ext e)
    have hc1 : c.val + 1 < n := by have := c.isLt; omega
    refine ⟨row n c, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      row n ⟨c.val + 1, hc1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
    · intro e
      have := congrFun e c
      simp only [row] at this
      have h1 : decide (c.val + 1 = n) = false := by simp; omega
      have h2 : decide (c.val ≤ c.val) = true := by simp
      have h3 : decide (c.val + 1 ≤ c.val) = false := by simp
      rw [h1, h2, h3] at this
      revert this
      cases decide (c.val < n / 2) <;> simp
    · intro j hj
      have hv : j.val ≠ c.val := fun e => hj (Fin.ext e)
      simp only [row]
      have h1 : decide (c.val + 1 ≤ j.val) = decide (c.val ≤ j.val) := by
        rw [decide_eq_decide]; omega
      rw [h1]

/-- **Inverse lower bound.** Every `B₂` circuit that inverts `fwd n` on all inputs has at
least `2n - ⌊n/2⌋ - 3` gates. -/
theorem inverse_size_ge {n : ℕ} (G : Circuit (fullSignature 2 Bool) n n)
    (h : ∀ x, G.eval B2 (fwd n x) = x) : 2 * n - n / 2 - 3 ≤ G.size := by
  by_cases hn : n - n / 2 < 2
  · omega
  have hpos : 0 < n := by omega
  have hch := chain_of_inverter G h ⟨n - 1, by omega⟩ (by simp; omega)
  have hb := chain_bound n (n - n / 2 - 2) (n - n / 2) _ _ _ hch
    (by
      intro a ha
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      exact weight_row k)
    (by omega) (by omega)
  have hc : (gateSet G.program B2).card ≤ G.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin G.size)))
      (f := fun j => G.program.gateFunction B2 j))
  have := hb.trans ((N_le_card _).trans hc)
  omega

/-! ## The gap -/

/-- **Feebly one-way gap.** For every `n ≥ 9` the permutation `fwd n` has a `B₂` circuit with
at most `n + 1` gates, while every `B₂` circuit computing its inverse has strictly more gates;
in fact at least `(3n - 6) / 2`, so the ratio tends to `3/2`. -/
theorem feebly_gap (n : ℕ) (hn : 9 ≤ n) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = fwd n x) ∧ F.size ≤ n + 1 ∧
      ∀ G : Circuit (fullSignature 2 Bool) n n, (∀ x, G.eval B2 (fwd n x) = x) →
        F.size < G.size ∧ 3 * n ≤ 2 * G.size + 6 := by
  obtain ⟨F, hF, hs⟩ := exists_forward n
  refine ⟨F, hF, hs, fun G hG => ?_⟩
  have := inverse_size_ge G hG
  omega

/-- The ratio in numbers: for `n ≥ 44`, every inverter is at least `1.4` times larger than the
forward circuit. -/
theorem feebly_ratio (n : ℕ) (hn : 44 ≤ n) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = fwd n x) ∧
      ∀ G : Circuit (fullSignature 2 Bool) n n, (∀ x, G.eval B2 (fwd n x) = x) →
        7 * F.size ≤ 5 * G.size := by
  obtain ⟨F, hF, hs⟩ := exists_forward n
  refine ⟨F, hF, fun G hG => ?_⟩
  have := inverse_size_ge G hG
  omega

/-! # Second family: the spider. Forward `n + o(n)`, inverse `2n - o(n)`

Parameters: `n` bits, leg length `d ≥ 1`. Vertex `0` is the root; the vertices `1 … n-1` are
cut into legs `{1..d}, {d+1..2d}, …` (the last leg may be shorter). The parent of `v ≥ 1` is
`0` if `v` starts a leg and `v - 1` otherwise.

* `y_v = x_v ⊕ x_{parent v}` for `v ≥ 1`;
* `y_0 = x_0 ⊕ ⨁_{legs i} (x_0 ⊕ x_{e_i})`, where `e_i` is the last vertex of leg `i`.

Inverse: `x_v = ⨁ { y_j : j is not on the path from the root to v }` (the root index `0` is
never on a path). Every row of the inverse matrix has at least `n - d` ones, and rows `v` and
`parent v` differ exactly in column `v`, so the rows form a `Chain` with anchor `0`.
-/

instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩

/-- Parent of `v` in the spider with leg length `d` (the root is its own parent). -/
def par (d : ℕ) {n : ℕ} (v : Fin n) : Fin n :=
  if (v.val - 1) % d = 0 then ⟨0, v.pos⟩ else ⟨v.val - 1, by have := v.isLt; omega⟩

/-- Last vertex of leg `i`. -/
def legEnd (n d : ℕ) (hn : 0 < n) (i : ℕ) : Fin n := ⟨min ((i + 1) * d) (n - 1), by omega⟩

/-- The spider map. -/
def spider (n d : ℕ) (x : Fin n → Bool) : Fin n → Bool := fun v =>
  if v.val = 0 then
    (Finset.range ((n - 2) / d + 1)).fold Bool.xor (x v)
      (fun i => xor (x v) (x (legEnd n d v.pos i)))
  else xor (x v) (x (par d v))

/-- Row `v` of the inverse matrix of the spider: column `j` is set iff `j` is not on the path
from the root to `v`, i.e. unless `1 ≤ j ≤ v` and `j`, `v` are in the same leg. -/
def srow (n d : ℕ) (v : Fin n) : Fin n → Bool := fun j =>
  !decide (1 ≤ j.val ∧ j.val ≤ v.val ∧ (j.val - 1) / d = (v.val - 1) / d)

/-- The inverse of the spider map. -/
def sinv (n d : ℕ) (y : Fin n → Bool) : Fin n → Bool := fun v => lin (srow n d v) y

/-! ### Tests on small cases -/

example : ∀ x : Fin 2 → Bool, spider 2 1 x = ![x 1, xor (x 1) (x 0)] := by decide
example : ∀ x : Fin 3 → Bool,
    spider 3 1 x = ![xor (xor (x 0) (x 1)) (x 2), xor (x 1) (x 0), xor (x 2) (x 0)] := by decide
example : ∀ x : Fin 3 → Bool, spider 3 2 x = ![x 2, xor (x 1) (x 0), xor (x 2) (x 1)] := by decide
example : ∀ x : Fin 2 → Bool, sinv 2 1 (spider 2 1 x) = x := by decide
example : ∀ x : Fin 3 → Bool, sinv 3 1 (spider 3 1 x) = x := by decide
example : ∀ x : Fin 3 → Bool, sinv 3 2 (spider 3 2 x) = x := by decide
example : ∀ y : Fin 3 → Bool, spider 3 1 (sinv 3 1 y) = y := by decide

/-! ### Arithmetic of legs -/

theorem path_root {d v j : ℕ} (hmod : (v - 1) % d = 0) (hv : 1 ≤ v) :
    (1 ≤ j ∧ j ≤ v ∧ (j - 1) / d = (v - 1) / d) ↔ j = v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a := Nat.div_add_mod (v - 1) d
    have b := Nat.mul_div_le (j - 1) d
    rw [hmod] at a
    rw [h3] at b
    omega
  · rintro rfl
    exact ⟨hv, le_rfl, rfl⟩

theorem path_step {d v j : ℕ} (hmod : (v - 1) % d ≠ 0) :
    (1 ≤ j ∧ j ≤ v ∧ (j - 1) / d = (v - 1) / d) ↔
      (j = v ∨ (1 ≤ j ∧ j ≤ v - 1 ∧ (j - 1) / d = (v - 1 - 1) / d)) := by
  have hv2 : 2 ≤ v := by
    by_contra hc
    have : v - 1 = 0 := by omega
    simp [this] at hmod
  have e : (v - 1) / d = (v - 1 - 1) / d := by
    obtain ⟨a, ha⟩ : ∃ a, v - 1 = a + 1 := ⟨v - 2, by omega⟩
    have hnd : ¬ d ∣ a + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, ← ha]; exact hmod
    rw [ha, Nat.add_sub_cancel, Nat.succ_div]
    simp [hnd]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hjv : j = v
    · exact Or.inl hjv
    · exact Or.inr ⟨h1, by omega, h3.trans e⟩
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨by omega, le_rfl, rfl⟩
    · exact ⟨h1, by omega, h3.trans e.symm⟩

theorem path_short {d v j : ℕ} (hd : 0 < d) (h : (j - 1) / d = (v - 1) / d) (h1 : 1 ≤ j) :
    v < j + d := by
  have a := Nat.lt_mul_div_succ (v - 1) hd
  have b := Nat.mul_div_le (j - 1) d
  rw [← h, Nat.mul_add, Nat.mul_one] at a
  omega

theorem legEnd_div {n d i : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (hi : i ≤ (n - 2) / d) :
    (min ((i + 1) * d) (n - 1) - 1) / d = i := by
  have h1 : i * d ≤ n - 2 := (Nat.mul_le_mul_right d hi).trans (Nat.div_mul_le_self _ _)
  apply Nat.div_eq_of_lt_le
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul]; omega

theorem end_path {n d i j : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (hi : i ≤ (n - 2) / d) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) :
    (1 ≤ j ∧ j ≤ min ((i + 1) * d) (n - 1) ∧
      (j - 1) / d = (min ((i + 1) * d) (n - 1) - 1) / d) ↔ i = (j - 1) / d := by
  rw [legEnd_div hd hn hi]
  constructor
  · rintro ⟨-, -, h⟩
    exact h.symm
  · rintro rfl
    refine ⟨hj1, ?_, rfl⟩
    have a := Nat.lt_mul_div_succ (j - 1) hd
    rw [Nat.mul_comm] at a
    omega

/-! ### `spider` and `sinv` are mutually inverse -/

theorem srow_xor_par {n d : ℕ} (v : Fin n) (hv : v.val ≠ 0) (j : Fin n) :
    xor (srow n d v j) (srow n d (par d v) j) = decide (j = v) := by
  have hjv : (j = v) ↔ j.val = v.val := Fin.ext_iff
  unfold par
  split
  · rename_i hmod
    have h1 := path_root (j := j.val) hmod (by omega)
    have h2 : ¬(1 ≤ j.val ∧ j.val ≤ 0 ∧ (j.val - 1) / d = (0 - 1) / d) := by omega
    change xor (!decide (1 ≤ j.val ∧ j.val ≤ v.val ∧ (j.val - 1) / d = (v.val - 1) / d))
      (!decide (1 ≤ j.val ∧ j.val ≤ 0 ∧ (j.val - 1) / d = (0 - 1) / d)) = _
    rw [decide_eq_false h2]
    by_cases hp : j = v
    · rw [decide_eq_true hp, decide_eq_true (h1.2 (hjv.1 hp))]; rfl
    · rw [decide_eq_false hp, decide_eq_false (fun h => hp (hjv.2 (h1.1 h)))]; rfl
  · rename_i hmod
    have h1 := path_step (j := j.val) hmod
    change xor (!decide (1 ≤ j.val ∧ j.val ≤ v.val ∧ (j.val - 1) / d = (v.val - 1) / d))
      (!decide (1 ≤ j.val ∧ j.val ≤ v.val - 1 ∧ (j.val - 1) / d = (v.val - 1 - 1) / d)) = _
    by_cases hp : j = v
    · have h3 : ¬(1 ≤ j.val ∧ j.val ≤ v.val - 1 ∧ (j.val - 1) / d = (v.val - 1 - 1) / d) := by
        have := hjv.1 hp
        omega
      rw [decide_eq_true hp, decide_eq_true (h1.2 (Or.inl (hjv.1 hp))), decide_eq_false h3]; rfl
    · by_cases hq : (1 ≤ j.val ∧ j.val ≤ v.val - 1 ∧ (j.val - 1) / d = (v.val - 1 - 1) / d)
      · rw [decide_eq_false hp, decide_eq_true (h1.2 (Or.inr hq)), decide_eq_true hq]; rfl
      · rw [decide_eq_false hp, decide_eq_false hq, decide_eq_false
          (fun h => (h1.1 h).elim (fun e => hp (hjv.2 e)) hq)]; rfl

theorem fold_lin {n : ℕ} {ι : Type} [DecidableEq ι] (s : Finset ι) (a : Fin n → Bool)
    (b : ι → Fin n → Bool) (y : Fin n → Bool) :
    s.fold Bool.xor (lin a y) (fun i => lin (b i) y) =
      lin (fun j => s.fold Bool.xor (a j) (fun i => b i j)) y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    rw [ih]
    exact (lin_xor _ _ y).symm

theorem fold_xor_indicator {ι : Type} [DecidableEq ι] (s : Finset ι) (b : Bool) (i0 : ι) :
    s.fold Bool.xor b (fun i => decide (i = i0)) = xor b (decide (i0 ∈ s)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi, ih]
    by_cases h : i = i0
    · subst h; simp [hi]
    · have : i0 ≠ i := fun e => h e.symm
      simp [h, this]

theorem spider_sinv {n d : ℕ} (hd : 0 < d) (y : Fin n → Bool) : spider n d (sinv n d y) = y := by
  funext v
  unfold spider
  split
  · rename_i hv
    simp only [sinv]
    have e1 : ∀ i, xor (lin (srow n d v) y) (lin (srow n d (legEnd n d v.pos i)) y) =
        lin (fun j => xor (srow n d v j) (srow n d (legEnd n d v.pos i) j)) y :=
      fun i => (lin_xor _ _ y).symm
    simp only [e1]
    rw [fold_lin]
    have e : (fun j : Fin n => (Finset.range ((n - 2) / d + 1)).fold Bool.xor (srow n d v j)
        (fun i => xor (srow n d v j) (srow n d (legEnd n d v.pos i) j))) =
        fun j => decide (j = v) := by
      funext j
      have hr : srow n d v j = true := by
        simp only [srow, hv]
        have : ¬(1 ≤ j.val ∧ j.val ≤ 0 ∧ (j.val - 1) / d = (0 - 1) / d) := by omega
        rw [decide_eq_false this]; rfl
      rw [hr]
      by_cases hj : j.val = 0
      · have hjv : j = v := Fin.ext (hj.trans hv.symm)
        have : ∀ i ∈ Finset.range ((n - 2) / d + 1),
            xor true (srow n d (legEnd n d v.pos i) j) = decide (i = (n - 2) / d + 1) := by
          intro i hi
          have hi' := Finset.mem_range.1 hi
          have h1 : ¬(1 ≤ j.val ∧ j.val ≤ (legEnd n d v.pos i).val ∧
              (j.val - 1) / d = ((legEnd n d v.pos i).val - 1) / d) := by omega
          simp only [srow]
          rw [decide_eq_false h1, decide_eq_false (by omega)]; rfl
        rw [Finset.fold_congr this, fold_xor_indicator]
        simp [hjv]
      · have hjv : j ≠ v := fun e => hj (by rw [e]; exact hv)
        have hjn := j.isLt
        have : ∀ i ∈ Finset.range ((n - 2) / d + 1),
            xor true (srow n d (legEnd n d v.pos i) j) = decide (i = (j.val - 1) / d) := by
          intro i hi
          have hi' := Finset.mem_range.1 hi
          have h1 := end_path (i := i) (j := j.val) hd (n := n) (by omega) (by omega) (by omega)
            (by omega)
          change xor true (!decide (1 ≤ j.val ∧ j.val ≤ min ((i + 1) * d) (n - 1) ∧
            (j.val - 1) / d = (min ((i + 1) * d) (n - 1) - 1) / d)) = _
          rw [decide_eq_decide.2 h1]
          cases decide (i = (j.val - 1) / d) <;> rfl
        rw [Finset.fold_congr this, fold_xor_indicator]
        have hmem : (j.val - 1) / d ∈ Finset.range ((n - 2) / d + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
        simp [hmem, hjv]
    rw [e, lin_unit]
  · rename_i hv
    simp only [sinv]
    rw [← lin_xor]
    have e : (fun j => xor (srow n d v j) (srow n d (par d v) j)) = fun j => decide (j = v) :=
      funext fun j => srow_xor_par v hv j
    rw [e, lin_unit]

theorem spider_injective {n d : ℕ} (hd : 0 < d) : Function.Injective (spider n d) :=
  Finite.injective_iff_surjective.2 fun y => ⟨sinv n d y, spider_sinv hd y⟩

theorem sinv_spider {n d : ℕ} (hd : 0 < d) (x : Fin n → Bool) : sinv n d (spider n d x) = x :=
  spider_injective hd (spider_sinv hd _)

/-- `spider n d` is a permutation of `{0,1}^n` with inverse `sinv n d`. -/
def spiderEquiv (n d : ℕ) (hd : 0 < d) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := spider n d
  invFun := sinv n d
  left_inv := sinv_spider hd
  right_inv := spider_sinv hd

/-! ### Forward upper bound: `n + 1 + 2⌊(n-2)/d⌋` gates -/

theorem spider_synth (n d : ℕ) :
    Synthesis B2 (inputs n) (Set.range fun (v : Fin n) (x : Fin n → Bool) => spider n d x v)
      (n + 1 + 2 * ((n - 2) / d)) := by
  have hin : ∀ i : Fin n, (fun x : Fin n → Bool => x i) ∈ inputs (U := Bool) n := fun i => ⟨i, rfl⟩
  have hop : ∀ f g : (Fin n → Bool) → Bool,
      Synthesis B2 {f, g} {fun x => Bool.xor (f x) (g x)} 1 := fun f g => by
    simpa using Synthesis.full_binary (Synthesis.of_mem (s := {f, g}) (by simp))
      (Synthesis.of_mem (by simp)) Bool.xor
  have h := Synthesis.family (I := B2) (s := inputs n)
    (fun (v : Fin n) (x : Fin n → Bool) => spider n d x v)
    (fun v => 1 + if v.val = 0 then 2 * ((n - 2) / d) + 1 else 0) (fun v => by
      by_cases hv : v.val = 0
      · have e : (fun x : Fin n → Bool => spider n d x v) = fun x =>
            (Finset.range ((n - 2) / d + 1)).fold Bool.xor (x v)
              (fun i => xor (x v) (x (legEnd n d v.pos i))) := by
          funext x; simp [spider, hv]
        rw [e]
        have := Synthesis.finset_fold (I := B2) (s := inputs n) Bool.xor 1 hop
          (Finset.range ((n - 2) / d + 1))
          (f := fun i (x : Fin n → Bool) => xor (x v) (x (legEnd n d v.pos i)))
          (cost := fun _ => 1) (seed := fun x => x v) (Synthesis.of_mem (hin v))
          (fun i _ => ((Synthesis.of_mem (hin v)).full_binary (Synthesis.of_mem (hin _)) xor).mono
            subset_rfl subset_rfl (by omega))
        refine this.mono subset_rfl subset_rfl ?_
        simp [hv]
        omega
      · have e : (fun x : Fin n → Bool => spider n d x v) = fun x => xor (x v) (x (par d v)) := by
          funext x; simp [spider, hv]
        rw [e]
        exact ((Synthesis.of_mem (hin v)).full_binary (Synthesis.of_mem (hin _)) xor).mono
          subset_rfl subset_rfl (by omega))
  refine h.mono subset_rfl subset_rfl ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ _k : Fin n, 1 = n := by simp
  have h2 : ∑ v : Fin n, (if v.val = 0 then 2 * ((n - 2) / d) + 1 else 0) ≤
      2 * ((n - 2) / d) + 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : (Finset.univ.filter fun v : Fin n => v.val = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    calc _ ≤ 1 * (2 * ((n - 2) / d) + 1) := Nat.mul_le_mul_right _ this
      _ = _ := Nat.one_mul _
  omega

/-- **Forward upper bound for the spider.** -/
theorem exists_spider_forward (n d : ℕ) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = spider n d x) ∧
      F.size ≤ n + 1 + 2 * ((n - 2) / d) := by
  obtain ⟨F, hF, hs⟩ := (spider_synth n d).exists_circuit_outputs
  exact ⟨F, fun x => hF x, hs⟩

/-! ### Inverse lower bound: `2n - d - 3` gates -/

/-- Every row of the inverse matrix of the spider has at least `n - d` ones. -/
theorem weight_srow {n d : ℕ} (hd : 0 < d) (v : Fin n) : n - d ≤ weight (srow n d v) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j => srow n d v j = true)
  have hz : (Finset.univ.filter fun j : Fin n => ¬ srow n d v j = true).card ≤ d := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun j : Fin n =>
        ¬ srow n d v j = true) (t := Finset.range d) (fun j => v.val - j.val) ?_ ?_
    · simpa using this
    · intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      simp only [srow, Bool.not_eq_false, decide_eq_true_eq,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hj'
      have := path_short hd hj'.2.2 hj'.1
      have := hj'.2.1
      exact Finset.mem_coe.2 (Finset.mem_range.2 (show v.val - j.val < d by omega))
    · intro j hj j' hj' e
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).2
      simp only [srow, Bool.not_eq_false, decide_eq_true_eq,
        Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2
      have := h1.2.1
      have := h2.2.1
      exact Fin.ext (by simp only at e; omega)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  unfold weight
  omega

/-- The gate functions of a circuit inverting the spider form a chain with anchor `0`. -/
theorem chain_of_spider_inverter {n d : ℕ} (hd : 0 < d) (G : Circuit (fullSignature 2 Bool) n n)
    (h : ∀ x, G.eval B2 (spider n d x) = x) (z : Fin n) (hz : z.val = 0) :
    Chain (gateSet G.program B2) (Finset.univ.image (srow n d)) z := by
  have hE : ∀ y, G.eval B2 y = sinv n d y := fun y => by
    have := h (sinv n d y)
    rwa [spider_sinv hd] at this
  refine ⟨sl_gateSet _ _ (fanInAtMost_two_full _), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    have e : lin (srow n d k) = G.program.wireFunction B2 (G.outputs k) := by
      funext y
      exact (congrFun (hE y) k).symm
    rw [e]
    exact isWire_wireFunction _ _ _
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    have : ¬(1 ≤ z.val ∧ z.val ≤ k.val ∧ (z.val - 1) / d = (k.val - 1) / d) := by omega
    simp only [srow]
    rw [decide_eq_false this]; rfl
  · intro c hc
    have hcv : c.val ≠ 0 := fun e => hc (Fin.ext (e.trans hz.symm))
    refine ⟨srow n d c, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      srow n d (par d c), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
    · intro e
      have h1 := srow_xor_par (d := d) c hcv c
      rw [congrFun e c] at h1
      simp at h1
    · intro j hj
      have h1 := srow_xor_par (d := d) c hcv j
      rw [decide_eq_false hj] at h1
      revert h1
      cases srow n d c j <;> cases srow n d (par d c) j <;> simp

/-- **Inverse lower bound for the spider.** Every `B₂` circuit that inverts `spider n d` on all
inputs has at least `2n - d - 3` gates. -/
theorem spider_inverse_size_ge {n d : ℕ} (hd : 0 < d) (G : Circuit (fullSignature 2 Bool) n n)
    (h : ∀ x, G.eval B2 (spider n d x) = x) : 2 * n - d - 3 ≤ G.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hch := chain_of_spider_inverter hd G h ⟨0, hpos⟩ rfl
  have hw : ∀ a ∈ Finset.univ.image (srow n d), n - d ≤ weight a := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact weight_srow hd k
  have hc : (gateSet G.program B2).card ≤ G.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin G.size)))
      (f := fun j => G.program.gateFunction B2 j))
  by_cases hn : n - d < 2
  · have hb := chain_bound_one n _ _ _ hch
    have := hb.trans ((N_le_card _).trans hc)
    omega
  · have hb := chain_bound n (n - d - 2) (n - d) _ _ _ hch hw (by omega) (by omega)
    have := hb.trans ((N_le_card _).trans hc)
    omega

/-! ### The gap: ratio tending to `2` -/

/-- **Spider gap, general leg length.** Forward: at most `n + 1 + 2⌊(n-2)/d⌋` gates.
Inverse: at least `2n - d - 3` gates. -/
theorem spider_gap (n d : ℕ) (hd : 0 < d) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = spider n d x) ∧
      F.size ≤ n + 1 + 2 * ((n - 2) / d) ∧
      ∀ G : Circuit (fullSignature 2 Bool) n n, (∀ x, G.eval B2 (spider n d x) = x) →
        2 * n - d - 3 ≤ G.size := by
  obtain ⟨F, hF, hs⟩ := exists_spider_forward n d
  exact ⟨F, hF, hs, fun G hG => spider_inverse_size_ge hd G hG⟩

/-- **Spider gap with `d = ⌊√n⌋`.** Forward at most `n + 2√n + 5` gates, inverse at least
`2n - √n - 3` gates. -/
theorem spider_gap_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = spider n (Nat.sqrt n) x) ∧
      F.size ≤ n + 2 * Nat.sqrt n + 5 ∧
      ∀ G : Circuit (fullSignature 2 Bool) n n, (∀ x, G.eval B2 (spider n (Nat.sqrt n) x) = x) →
        2 * n - Nat.sqrt n - 3 ≤ G.size := by
  have hs0 : 0 < Nat.sqrt n := Nat.sqrt_pos.2 hn
  obtain ⟨F, hF, hs, hG⟩ := spider_gap n (Nat.sqrt n) hs0
  refine ⟨F, hF, hs.trans ?_, hG⟩
  have h1 : (n - 2) / Nat.sqrt n ≤ Nat.sqrt n + 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred hs0]
    have := Nat.lt_succ_sqrt n
    simp only [Nat.succ_eq_add_one] at this
    have h' : n ≤ Nat.sqrt n * (Nat.sqrt n + 2) := by nlinarith
    omega
  omega

/-- **Ratio tending to `2`.** For every `k ≥ 1` and every `n ≥ (5k + 13)²`, every circuit
inverting `spider n ⌊√n⌋` is at least `2 - 1/k` times larger than some circuit computing it:
`(2k - 1) · |F| ≤ k · |G|`. -/
theorem feebly_ratio_two (k n : ℕ) (hk : 1 ≤ k) (hn : (5 * k + 13) ^ 2 ≤ n) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = spider n (Nat.sqrt n) x) ∧
      ∀ G : Circuit (fullSignature 2 Bool) n n, (∀ x, G.eval B2 (spider n (Nat.sqrt n) x) = x) →
        (2 * k - 1) * F.size ≤ k * G.size := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  obtain ⟨F, hF, hs, hG⟩ := spider_gap_sqrt n hn1
  refine ⟨F, hF, fun G hGinv => ?_⟩
  have hg := hG G hGinv
  have hsq : 5 * k + 13 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt, ← pow_two]; exact hn
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  set s := Nat.sqrt n with hs_def
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e]
  have h3 : 2 * n ≤ G.size + s + 3 := by omega
  nlinarith [Nat.mul_le_mul_right s hsq, Nat.mul_le_mul_left (2 * k + 1) hs,
    Nat.mul_le_mul_left (k + 1) h3]

/-! # The `OneWaySecure` format: what is true and what is not

Both families are permutations, so "the attacker inverts at `x`" means `A (f x) = x`.

* True (worst case only): no attacker below the inverse lower bound inverts on *all* inputs,
  i.e. `OneWaySecure` holds with `ε = 1 - 2⁻ⁿ`.
* False (average case): for `fwd n` an attacker with `n - 1` gates, fewer than the forward
  circuit, inverts on exactly half of the inputs. So `OneWaySecure` fails for every `ε < 1/2`.
-/

/-- Worst-case inversion lower bound, restated in the `OneWaySecure` format: an attacker smaller
than the bound `B` fails on at least one of the `2 ^ n` inputs. -/
theorem oneWaySecure_of_inverse_bound {n : ℕ} (F : Circuit (fullSignature 2 Bool) n n)
    (φ : (Fin n → Bool) → Fin n → Bool) (hF : ∀ x, F.eval B2 x = φ x)
    (hinj : Function.Injective φ) (B S : ℕ)
    (hB : ∀ G : Circuit (fullSignature 2 Bool) n n, (∀ x, G.eval B2 (φ x) = x) → B ≤ G.size)
    (hS : S < B) : FineGrained.OneWaySecure B2 F S (1 - 1 / 2 ^ n) := by
  intro A hA
  have hex : ∃ x, ¬FineGrained.Inverts B2 F A x := by
    by_contra hall
    have hall' : ∀ x, FineGrained.Inverts B2 F A x := fun x =>
      by_contra fun hx => hall ⟨x, hx⟩
    have := hB A (fun x => by
      have h := hall' x
      unfold FineGrained.Inverts at h
      simp only [hF] at h
      exact hinj h)
    omega
  obtain ⟨x, hx⟩ := hex
  have hsub : (Finset.univ.filter fun x => FineGrained.Inverts B2 F A x) ⊆
      Finset.univ.erase x := by
    intro t ht
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact hx (Finset.mem_filter.1 ht).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hcard
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : (Finset.univ.filter fun x => FineGrained.Inverts B2 F A x).card + 1 ≤ 2 ^ n := by
    omega
  have h2 : (((Finset.univ.filter fun x => FineGrained.Inverts B2 F A x).card : ℚ)) + 1 ≤ 2 ^ n := by
    exact_mod_cast h1
  have hne : (2 : ℚ) ^ n ≠ 0 := by positivity
  have e : (1 - 1 / 2 ^ n : ℚ) * 2 ^ n = 2 ^ n - 1 := by
    rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ hne]
  rw [e]
  linarith

/-- **The spider as a fine-grained one-way function, worst case.** Honest size
`n + 1 + 2⌊(n-2)/d⌋`; every attacker with fewer than `2n - d - 3` gates fails on some input. -/
theorem spider_isOneWay_worstCase (n d S : ℕ) (hd : 0 < d) (hS : S < 2 * n - d - 3) :
    ∃ F : Circuit (fullSignature 2 Bool) n n, (∀ x, F.eval B2 x = spider n d x) ∧
      FineGrained.IsOneWay B2 F (n + 1 + 2 * ((n - 2) / d)) S (1 - 1 / 2 ^ n) := by
  obtain ⟨F, hF, hs⟩ := exists_spider_forward n d
  exact ⟨F, hF, hs, oneWaySecure_of_inverse_bound F _ hF (spider_injective hd) _ S
    (fun G hG => spider_inverse_size_ge hd G hG) hS⟩

/-! ### The cheap attacker for `fwd n` -/

/-- The attacker: guess `x_{n-1} := y_{n-1}`, then `x_k := x_{k+1} ⊕ y_k`. Written here through
the true inverse: every output is off by the same bit `inv y (n-1) ⊕ y (n-1)`. -/
def att (n : ℕ) (y : Fin n → Bool) : Fin n → Bool := fun k =>
  xor (inv n y k) (xor (inv n y ⟨n - 1, by have := k.isLt; omega⟩)
    (y ⟨n - 1, by have := k.isLt; omega⟩))

theorem att_last {n : ℕ} (y : Fin n → Bool) (k : Fin n) (hk : k.val + 1 = n) :
    att n y k = y k := by
  have e : (⟨n - 1, by have := k.isLt; omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
  unfold att
  rw [e]
  cases inv n y k <;> cases y k <;> rfl

theorem att_step {n : ℕ} (y : Fin n → Bool) (k : Fin n) (h : k.val + 1 < n) :
    att n y k = xor (att n y ⟨k.val + 1, h⟩) (y k) := by
  have h1 := congrFun (fwd_inv n y) k
  simp only [fwd, h, dite_true] at h1
  unfold att
  rw [← h1]
  change xor (inv n y k) (xor (inv n y ⟨n - 1, _⟩) (y ⟨n - 1, _⟩)) =
    xor (xor (inv n y ⟨k.val + 1, h⟩) (xor (inv n y ⟨n - 1, _⟩) (y ⟨n - 1, _⟩)))
      (xor (inv n y k) (inv n y ⟨k.val + 1, h⟩))
  cases inv n y k <;> cases inv n y ⟨k.val + 1, h⟩ <;>
    cases (xor (inv n y ⟨n - 1, by omega⟩) (y ⟨n - 1, by omega⟩)) <;> rfl

theorem att_synth (n : ℕ) : ∀ t, t < n →
    Synthesis B2 (inputs n)
      {f | ∃ k : Fin n, n - 1 - t ≤ k.val ∧ f = fun y => att n y k} t
  | 0, h0 => by
    refine Synthesis.of_subset ?_
    rintro f ⟨k, hk, rfl⟩
    have hk' : k.val + 1 = n := by have := k.isLt; omega
    refine ⟨k, ?_⟩
    funext y
    exact (att_last y k hk').symm
  | t + 1, ht => by
    have ih := att_synth n t (by omega)
    let k0 : Fin n := ⟨n - 2 - t, by omega⟩
    have hk0 : k0.val + 1 < n := by simp only [k0]; omega
    have hstep : Synthesis B2 (inputs n ∪ {f | ∃ k : Fin n, n - 1 - t ≤ k.val ∧
        f = fun y => att n y k}) {fun y => att n y k0} 1 := by
      have e : (fun y => att n y k0) =
          fun y : Fin n → Bool => xor (att n y ⟨k0.val + 1, hk0⟩) (y k0) := by
        funext y; exact att_step y k0 hk0
      rw [e]
      exact ((Synthesis.of_mem (Or.inr ⟨⟨k0.val + 1, hk0⟩, by simp only [k0]; omega, rfl⟩)).full_binary
        (Synthesis.of_mem (Or.inl ⟨k0, rfl⟩)) xor).mono subset_rfl subset_rfl (by omega)
    refine (ih.comp hstep).mono subset_rfl ?_ le_rfl
    rintro f ⟨k, hk, rfl⟩
    by_cases hkk : k = k0
    · exact Or.inr (by rw [hkk]; rfl)
    · have hv : k.val ≠ k0.val := fun e => hkk (Fin.ext e)
      simp only [k0] at hv
      exact Or.inl ⟨k, by omega, rfl⟩

theorem card_eq_half {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    2 * (Finset.univ.filter fun x : Fin n → Bool => x i = x j).card = 2 ^ n := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun x => x i = x j)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
  have hb : (Finset.univ.filter fun x : Fin n → Bool => x i = x j).card =
      (Finset.univ.filter fun x : Fin n → Bool => ¬x i = x j).card := by
    refine Finset.card_bij (fun x _ => Function.update x i (!x i)) ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [Function.update_self, Function.update_of_ne (Ne.symm hij), ← hx']
      cases x i <;> simp
    · intro x _ x' _ e
      funext t
      by_cases ht : t = i
      · have := congrFun e i
        rw [Function.update_self, Function.update_self] at this
        rw [ht]
        revert this
        cases x i <;> cases x' i <;> simp
      · have := congrFun e t
        rwa [Function.update_of_ne ht, Function.update_of_ne ht] at this
    · intro x' hx'
      have hx'' := (Finset.mem_filter.1 hx').2
      refine ⟨Function.update x' i (!x' i), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
        revert hx''
        cases x' i <;> cases x' j <;> simp
      · funext t
        by_cases ht : t = i
        · rw [ht, Function.update_self, Function.update_self]; simp
        · rw [Function.update_of_ne ht, Function.update_of_ne ht]
  omega

/-- **No average-case security.** For `n ≥ 2`, an attacker with `n - 1` gates (two fewer than
the forward circuit of `exists_forward`) inverts `fwd n` on at least half of the inputs; hence
`OneWaySecure` fails for every `ε < 1/2` as soon as the attacker budget is `n - 1`. -/
theorem fwd_not_oneWay_half (n S : ℕ) (hn : 2 ≤ n) (hS : n - 1 ≤ S) (ε : ℚ) (hε : ε < 1 / 2)
    (F : Circuit (fullSignature 2 Bool) n n) (hF : ∀ x, F.eval B2 x = fwd n x) :
    ¬FineGrained.OneWaySecure B2 F S ε := by
  intro hsec
  have hsyn := att_synth n (n - 1) (by omega)
  have hsyn' : Synthesis B2 (inputs n) (Set.range fun (k : Fin n) (y : Fin n → Bool) => att n y k)
      (n - 1) := hsyn.mono subset_rfl (by rintro _ ⟨k, rfl⟩; exact ⟨k, by omega, rfl⟩) le_rfl
  obtain ⟨A, hA, hAs⟩ := hsyn'.exists_circuit_outputs
  have hle := hsec A (hAs.trans hS)
  let i0 : Fin n := ⟨0, by omega⟩
  let m : Fin n := ⟨n / 2, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ m := fun e => by
    have := congrArg Fin.val e
    simp only [i0, m] at this
    omega
  have hsub : (Finset.univ.filter fun x : Fin n → Bool => x i0 = x m) ⊆
      Finset.univ.filter fun x => FineGrained.Inverts B2 F A x := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold FineGrained.Inverts
    simp only [hF]
    congr 1
    have hAe : A.eval B2 (fwd n x) = att n (fwd n x) := hA (fwd n x)
    rw [hAe]
    funext k
    have hl : fwd n x l = xor (xor (x i0) (x m)) (x l) := by
      have hlt : ¬(n - 1 + 1 < n) := by omega
      simp only [fwd, l, i0, m, hlt, ↓reduceDIte]
    change xor (inv n (fwd n x) k) (xor (inv n (fwd n x) l) (fwd n x l)) = x k
    rw [inv_fwd, hl, hx']
    cases x k <;> cases x m <;> cases x l <;> rfl
  have hc := Finset.card_le_card hsub
  have hhalf := card_eq_half i0 m hne
  have hpos : (0 : ℚ) < 2 ^ n := by positivity
  have h1 : (2 : ℚ) ^ n ≤ 2 * ((Finset.univ.filter fun x => FineGrained.Inverts B2 F A x).card : ℚ) := by
    have : 2 ^ n ≤ 2 * (Finset.univ.filter fun x => FineGrained.Inverts B2 F A x).card := by omega
    exact_mod_cast this
  nlinarith

end SortVsCheck.Feebly
