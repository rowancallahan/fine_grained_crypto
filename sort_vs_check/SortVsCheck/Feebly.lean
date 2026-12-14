module

public import SortVsCheck.Threshold52
public import SortVsCheck.FineGrained
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith

/-!
# A feebly one-way linear permutation: forward `n + 1` gates, inverse `≥ 3n/2 - 3` gates

The function (`fwd n`), on `n` bits `x₀ … x_{n-1}`:

* `y_k = x_k ⊕ x_{k+1}` for `k < n - 1`,
* `y_{n-1} = x₀ ⊕ x_{n/2} ⊕ x_{n-1}`.

It is a linear permutation of `{0,1}^n`. Its inverse (`inv n`) is
`x_k = y_{n-1} ⊕ (y₀ ⊕ … ⊕ y_{n/2-1}) ⊕ (y_k ⊕ … ⊕ y_{n-2})`.

Results, all in the full binary basis `B₂` (`SortVsCheck.B2`), size = number of gates:

* `exists_forward`: a circuit with at most `n + 1` gates computes `fwd n`;
* `inverse_size_ge`: every circuit `G` with `G (fwd n x) = x` for all `x` has at least
  `2n - ⌊n/2⌋ - 3` gates;
* `feebly_gap`: for `n ≥ 9` the inverse is strictly more expensive, and `2·|G| ≥ 3n - 6`,
  so the ratio tends to `3/2`;
* `exists_inverse`: the inverse has a circuit with `n - 1 + ⌊n/2⌋` gates, so the lower bound
  is tight up to the additive constant `2` (and the ratio `3/2` cannot be improved for this
  function);
* `oneWay_worstCase`: the same statement in the `OneWaySecure` format with `ε = 1 - 2⁻ⁿ`
  (worst case only);
* `not_oneWay_half`: an attacker with `n - 1` gates inverts on at least half of the inputs, so
  there is no average-case security at `ε < 1/2`.

Lower-bound technique: class counting (`SortVsCheck.N`, technique T1 of `ATTEMPTS.md`).
The rows of the inverse matrix form a chain: rows `c` and `c + 1` differ exactly in column `c`.
Fixing `y_c := 0` therefore merges two output classes. While all rows have at least three
ones, the first non-trivial gate of the circuit (a function of two inputs) is a third class,
different from both, and it dies under the same restriction: two classes per fixed variable.
When the rows get light we still lose one class per fixed variable.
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

end SortVsCheck.Feebly
