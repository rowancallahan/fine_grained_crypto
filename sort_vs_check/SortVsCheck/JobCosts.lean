module

public import SortVsCheck.CompareProps
public import SortVsCheck.WeakNoShare
public import SortVsCheck.Place2
public import SortVsCheck.PlaceMux
public import SortVsCheck.PlaceRoute
public import SortVsCheck.Max
public import SortVsCheck.MuxBound
public import SortVsCheck.ComparatorU2
public import SortVsCheck.Tiny.NewUpper33
public import SortVsCheck.CheckerLower
public import SortVsCheck.Checker
public import SortVsCheck.CheckerTwo

/-!
# Job cost table for three keys (`B₂`), Lean side

A "job" is one function of three `w`-bit keys that a sorter has to realise.  This file collects, per
job, the proved lower bound, the proved upper bound (when there is one in Lean), and states the
missing entries as named `Prop`s.  The table with data and the `w = 32` column is
`data/core/JOBS.md`.

* **J1** equality `[a = b]`: exact `2w - 1` (`eq_size_ge`, `eq_upper`; both new here).
* **J2** compare `[a ≤ b]`: `2w - 1 ≤ · ≤ 4w - 3`, exact at `w = 1, 2` (restated from `CompareProps`).
* **J3** check sortedness of 3 keys: `3w - 1 ≤ · ≤ 8w - 5` (restated).
* **J4** order type of 3 keys.  Only the comparison-bit encoding `ORDER3` is formal here
  (`ComputesOrder3`): `order3_size_ge_cmp` (any lower bound for `[a ≤ b]` transfers), and
  `order3_size_ge_essential` (`3w - 3`).  General encodings: `OrderCodeLowerOpen`.
* **J5** MOVE given the oracle (PLACE): restated (`job5_*`); the `n = 3` bound is `Place3LowerOpen`.
* **J6** min / max / median alone: `(n-1) w` for max (restated) and for min (new, `min_size_ge`);
  median is `MedianLowerOpen`.
* **J7** full sort: `6w`, `7w - 1` (`w ≥ 3`) restated, and the 50-gate `w = 3` sorter.
* `JobNoOverlapOpen`: `SORT ≥ J4 + J5 - σ(w)`, the "no overlap" target (open).
-/

@[expose] public section

namespace SortVsCheck
namespace JobCosts
open Cslib.Circuits

/-! ### Essential-input lemma -/

/-- If every input of `C` is essential, then `m ≤ size + o`. -/
theorem size_ge_of_essential {m o : ℕ} (C : Circuit (fullSignature 2 Bool) m o)
    (h : ∀ p : Fin m, EssentialAt (C.eval B2) p) : m ≤ C.size + o := by
  have hb := C.essential_le_size (interpretation := B2) (target := C.eval B2)
    (selected := Finset.univ) (fun _ => rfl) (fun p _ => h p) (fanInAtMost_two_full C.program)
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  omega

/-! ### J1: equality of two keys -/

/-- `[a = b]` for the two `w`-bit keys of `x`. -/
def EQ (w : ℕ) (x : Fin (2 * w) → Bool) : Bool :=
  decide (key x (0 : Fin 2) = key x (1 : Fin 2))

/-- `C` computes `EQ w`. -/
def ComputesEQ (w : ℕ) (C : Circuit (fullSignature 2 Bool) (2 * w) 1) : Prop :=
  ∀ x, C.eval B2 x 0 = EQ w x

theorem eq_essential {w : ℕ} {C : Circuit (fullSignature 2 Bool) (2 * w) 1}
    (hC : ComputesEQ w C) (p : Fin (2 * w)) : EssentialAt (C.eval B2) p := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have hpos : ∀ (a b : Fin 2) (j : Fin w), a ≠ b → (pos a j : Fin (2 * w)) ≠ pos b j := by
    intro a b j hab h
    apply hab
    have h1 := congrArg Fin.val h
    simp only [pos] at h1
    have : (a : ℕ) * w = b * w := by omega
    have hw : 0 < w := by have := j.isLt; omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hw this)
  refine ⟨fun _ => false, Function.update (fun _ => false) (pos i j) true, ?_, fun he => ?_⟩
  · intro k hk
    simp [Function.update_of_ne hk]
  · have h0 := hC (fun _ => false)
    have h1 := hC (Function.update (fun _ => false) (pos i j) true)
    have he0 := congrFun he 0
    rw [h0, h1] at he0
    have hT : EQ w (fun _ => false) = true := by
      simp only [EQ, decide_eq_true_eq]
      rfl
    have hF : EQ w (Function.update (fun _ => false) (pos i j) true) = false := by
      simp only [EQ, decide_eq_false_iff_not]
      intro hk
      have := congrFun hk j
      simp only [key] at this
      fin_cases i
      · have h2 : (pos (1 : Fin 2) j : Fin (2 * w)) ≠ pos 0 j := hpos 1 0 j (by decide)
        simp [Function.update_of_ne h2] at this
      · have h2 : (pos (0 : Fin 2) j : Fin (2 * w)) ≠ pos 1 j := hpos 0 1 j (by decide)
        simp [Function.update_of_ne h2] at this
    rw [hT, hF] at he0
    exact absurd he0 (by decide)

/-- **J1 lower bound**: comparing two `w`-bit keys for equality needs `2w - 1` gates
(all `2w` inputs are essential). -/
theorem eq_size_ge {w : ℕ} (C : Circuit (fullSignature 2 Bool) (2 * w) 1) (h : ComputesEQ w C) :
    2 * w - 1 ≤ C.size := by
  have := size_ge_of_essential C (eq_essential h)
  omega

/-- The equality function of two words read from the inputs. -/
def eqW {N w : ℕ} (α β : Fin w → Fin N) (x : Fin N → Bool) : Bool := decide (x ∘ α = x ∘ β)

theorem eqW_succ {N w : ℕ} (α β : Fin (w + 1) → Fin N) (x : Fin N → Bool) :
    eqW α β x = (eqW (fun j : Fin w => α j.castSucc) (fun j => β j.castSucc) x &&
      decide (x (α (Fin.last w)) = x (β (Fin.last w)))) := by
  unfold eqW
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h j.castSucc, congrFun h (Fin.last w)⟩
  · rintro ⟨h1, h2⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast j => exact congrFun h1 j

theorem eqW_zero {N : ℕ} (α β : Fin 1 → Fin N) (x : Fin N → Bool) :
    eqW α β x = decide (x (α 0) = x (β 0)) := by
  simp [eqW, funext_iff, Fin.forall_fin_one]

theorem eqW_synth {N : ℕ} {s : Set ((Fin N → Bool) → Bool)} (hin : inputs N ⊆ s) :
    ∀ (w : ℕ) (α β : Fin (w + 1) → Fin N), Synthesis B2 s {eqW α β} (2 * w + 1) := by
  intro w
  induction w with
  | zero =>
    intro α β
    have h := (Synthesis.of_mem (hin ⟨α 0, rfl⟩ : (fun x : Fin N → Bool => x (α 0)) ∈ s)).combine
      (Synthesis.of_mem (hin ⟨β 0, rfl⟩ : (fun x : Fin N → Bool => x (β 0)) ∈ s))
      (b2_gate (fun x : Fin N → Bool => x (α 0)) (fun x => x (β 0)) fun a b => decide (a = b))
    have e : eqW α β = fun x => decide (x (α 0) = x (β 0)) := funext fun x => eqW_zero α β x
    rw [e]
    simpa using h
  | succ w ih =>
    intro α β
    have h1 := ih (fun j => α j.castSucc) (fun j => β j.castSucc)
    have h2 := (Synthesis.of_mem (hin ⟨α (Fin.last (w + 1)), rfl⟩ :
        (fun x : Fin N → Bool => x (α (Fin.last (w + 1)))) ∈ s)).combine
      (Synthesis.of_mem (hin ⟨β (Fin.last (w + 1)), rfl⟩ :
        (fun x : Fin N → Bool => x (β (Fin.last (w + 1)))) ∈ s))
      (b2_gate (fun x : Fin N → Bool => x (α (Fin.last (w + 1))))
        (fun x => x (β (Fin.last (w + 1)))) fun a b => decide (a = b))
    have h3 := h1.combine h2 (b2_gate _ _ and)
    have e : eqW α β = fun x =>
        (eqW (fun j : Fin (w + 1) => α j.castSucc) (fun j => β j.castSucc) x &&
          decide (x (α (Fin.last (w + 1))) = x (β (Fin.last (w + 1))))) :=
      funext fun x => eqW_succ α β x
    rw [e]
    have hc : 2 * w + 1 + (0 + 0 + 1) + 1 = 2 * (w + 1) + 1 := by omega
    rw [← hc]
    exact h3

/-- **J1 upper bound**: equality of two `w`-bit keys has a `B₂` circuit with `2w - 1` gates. -/
theorem eq_upper {w : ℕ} (hw : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesEQ w C ∧ C.size ≤ 2 * w - 1 := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have h := eqW_synth (N := 2 * (w + 1)) (s := inputs _) subset_rfl w
    (fun j => pos (0 : Fin 2) j) (fun j => pos (1 : Fin 2) j)
  obtain ⟨C, hC, hs⟩ := h.exists_circuit
  refine ⟨C, fun x => ?_, by omega⟩
  rw [hC x, single_apply]
  rfl

/-- **J1 exact value**: `2w - 1`. -/
theorem eq_exact {w : ℕ} (hw : 1 ≤ w) :
    (∃ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesEQ w C ∧ C.size = 2 * w - 1) ∧
      ∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesEQ w C → 2 * w - 1 ≤ C.size := by
  refine ⟨?_, fun C h => eq_size_ge C h⟩
  obtain ⟨C, hC, hs⟩ := eq_upper hw
  exact ⟨C, hC, le_antisymm hs (eq_size_ge C hC)⟩

/-! ### J2: compare one pair (restated from `CompareProps`, `Tiny.Check22`, `ComparatorU2`) -/

/-- J2 upper bound `4w - 3` (`cmp_upper`). -/
theorem job2_upper {w : ℕ} (hw : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C ∧ C.size ≤ 4 * w - 3 :=
  cmp_upper hw

/-- J2 lower bound `2w - 1` (input support). -/
theorem job2_lower {w : ℕ} (C : Circuit (fullSignature 2 Bool) (2 * w) 1) (h : ComputesLE w C) :
    2 * w - 1 ≤ C.size :=
  cmpLowerOpen_two_mul_sub_one w C h

/-- J2 exact value `1` at `w = 1`. -/
theorem job2_exact_one (C : Circuit (fullSignature 2 Bool) (2 * 1) 1) (h : ComputesLE 1 C) :
    4 * 1 - 3 ≤ C.size :=
  cmpLowerAt_four_one C h

/-- J2 exact value `5` at `w = 2`. -/
theorem job2_exact_two (C : Circuit (fullSignature 2 Bool) (2 * 2) 1) (h : ComputesLE 2 C) :
    4 * 2 - 3 ≤ C.size :=
  cmpLowerAt_four_two C h

/-- J2 in the basis `U₂` (no XOR): `3w - 1`. -/
theorem job2_u2_lower {w : ℕ} (hw : 2 ≤ w) (C : Circuit U2.u2Signature (2 * w) 1)
    (h : ChecksSorted U2.u2Interpretation C) : 3 * w - 1 ≤ C.size :=
  U2.checker_size_ge_u2 hw C h

/-! ### J3: check sortedness of three keys -/

/-- J3 upper bound `8w - 5`. -/
theorem job3_upper {w : ℕ} (hw : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (3 * w) 1, ChecksSorted B2 C ∧ C.size ≤ 8 * w - 5 := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := 3) (w := w) (by omega) hw
  exact ⟨C, hC, by omega⟩

/-- J3 upper bound `9` at `w = 2` (the two-bit checker). -/
theorem job3_upper_two :
    ∃ C : Circuit (fullSignature 2 Bool) (3 * 2) 1, ChecksSorted B2 C ∧ C.size ≤ 9 := by
  obtain ⟨C, hC, hs⟩ := CheckerTwo.exists_checker_B2_two (n := 3) (by omega)
  exact ⟨C, hC, by omega⟩

/-- J3 lower bound `3w - 1`. -/
theorem job3_lower {w : ℕ} (C : Circuit (fullSignature 2 Bool) (3 * w) 1) (h : ChecksSorted B2 C) :
    3 * w - 1 ≤ C.size :=
  checker_size_ge (by omega) C h

/-- J3 exact value `3` at `w = 1`. -/
theorem job3_exact_one (C : Circuit (fullSignature 2 Bool) (3 * 1) 1) (h : ChecksSorted B2 C) :
    3 ≤ C.size :=
  one_bit_checker_three C h

/-! ### J4: order type of three keys -/

/-- `[x_i ≤ x_j]` on three keys. -/
def LE3 (w : ℕ) (i j : Fin 3) (x : Fin (3 * w) → Bool) : Bool :=
  decide (val (key x i) ≤ val (key x j))

/-- The three comparison bits: `0 ↦ [a ≤ b]`, `1 ↦ [a ≤ c]`, `2 ↦ [b ≤ c]` (the stable order type). -/
def Order3 (w : ℕ) (x : Fin (3 * w) → Bool) : Fin 3 → Bool :=
  fun k => if k = 0 then LE3 w 0 1 x else if k = 1 then LE3 w 0 2 x else LE3 w 1 2 x

/-- The outputs of `C` are exactly the three comparison bits (encoding E3). -/
def ComputesOrder3 (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) 3) : Prop :=
  ∀ x, C.eval B2 x = Order3 w x

/-- The output wires of `C` (any number `k`, any code) determine the order type: two inputs with the
same outputs have the same comparison bits.  With `k = 3` wires this is "any encoding of the six
order types in three bits". -/
def DeterminesOrder {k : ℕ} (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) k) : Prop :=
  ∀ x y, C.eval B2 x = C.eval B2 y → Order3 w x = Order3 w y

theorem computesOrder3_determines {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 3}
    (h : ComputesOrder3 w C) : DeterminesOrder w C := fun x y hxy => by
  rw [← h x, ← h y, hxy]

/-- Drop the third key (read it as key 0): a map `Fin (3 w) → Fin (2 w)`. -/
def drop3 (w : ℕ) : Fin (3 * w) → Fin (2 * w) := fun p =>
  ⟨p.val % (2 * w), Nat.mod_lt _ (by have := p.isLt; omega)⟩

theorem key0_drop3 {w : ℕ} (x : Fin (2 * w) → Bool) :
    key (x ∘ drop3 w) (0 : Fin 3) = key x (0 : Fin 2) := by
  funext j
  simp only [key, pos, Function.comp, drop3]
  congr 1
  apply Fin.ext
  have := j.isLt
  simp only [Fin.val_zero, zero_mul, zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem key1_drop3 {w : ℕ} (x : Fin (2 * w) → Bool) :
    key (x ∘ drop3 w) (1 : Fin 3) = key x (1 : Fin 2) := by
  funext j
  simp only [key, pos, Function.comp, drop3]
  congr 1
  apply Fin.ext
  have := j.isLt
  simp only [Fin.val_one, one_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- **J4 ≥ J2 (E3 encoding).**  A circuit for the three comparison bits yields a circuit for
`[a ≤ b]` of the same size (output 0, third key read as key 0). -/
theorem order3_to_cmp {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 3}
    (h : ComputesOrder3 w C) :
    ∃ D : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w D ∧ D.size = C.size := by
  refine ⟨(C.comapOutputs (fun _ : Fin 1 => (0 : Fin 3))).mapInputs (drop3 w), fun x => ?_, rfl⟩
  have e : ((C.comapOutputs (fun _ : Fin 1 => (0 : Fin 3))).mapInputs (drop3 w)).eval B2 x
      (0 : Fin 1) = C.eval B2 (x ∘ drop3 w) (0 : Fin 3) := by
    simp only [Circuit.eval_mapInputs, Circuit.eval_comapOutputs]
    rfl
  rw [e, h]
  simp [Order3, LE3, LE, key0_drop3, key1_drop3]

/-- **J4 lower bound from J2** (E3 encoding): `2w - 1`; `4w - 3` at `w = 1, 2`. -/
theorem order3_size_ge_cmp {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 3}
    (h : ComputesOrder3 w C) : 2 * w - 1 ≤ C.size := by
  obtain ⟨D, hD, hs⟩ := order3_to_cmp h
  rw [← hs]
  exact job2_lower D hD

theorem order3_size_ge_two {C : Circuit (fullSignature 2 Bool) (3 * 2) 3}
    (h : ComputesOrder3 2 C) : 5 ≤ C.size := by
  obtain ⟨D, hD, hs⟩ := order3_to_cmp h
  rw [← hs]
  exact job2_exact_two D hD

theorem le3_unit_pos {w : ℕ} (P : Fin 3 → Bool) (j : Fin w) (a b : Fin 3) (ha : P a = true)
    (hb : P b = false) : LE3 w a b (unitKeys P j) = false := by
  have h1 := val_key_unitKeys_pos P j a ha
  have h2 := val_key_unitKeys_zero P j b hb
  simp only [LE3, decide_eq_false_iff_not]
  omega

theorem le3_unit_eq {w : ℕ} (P : Fin 3 → Bool) (j : Fin w) (a b : Fin 3) (h : P a = P b) :
    LE3 w a b (unitKeys P j) = true := by
  have : key (unitKeys P j) a = key (unitKeys P j) b := by
    funext j'; simp [unitKeys, key, h]
  simp [LE3, this]

/-- Every input bit is essential for any circuit whose outputs determine the order type. -/
theorem order_essential {k w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) k}
    (hD : DeterminesOrder w C) (p : Fin (3 * w)) : EssentialAt (C.eval B2) p := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  -- inputs `x`, `y` differing only at `pos i j`, with different comparison bits
  have key_lemma : ∀ (P Q : Fin 3 → Bool) (a b : Fin 3) (kk : Fin 3),
      (∀ t, t ≠ i → P t = Q t) → P i ≠ Q i →
      Order3 w (unitKeys P j) kk = LE3 w a b (unitKeys P j) →
      Order3 w (unitKeys Q j) kk = LE3 w a b (unitKeys Q j) →
      LE3 w a b (unitKeys P j) ≠ LE3 w a b (unitKeys Q j) →
      EssentialAt (C.eval B2) (pos i j) := by
    intro P Q a b kk hPQ hi hP hQ hne
    refine ⟨unitKeys P j, unitKeys Q j, ?_, fun he => ?_⟩
    · intro k hk
      obtain ⟨t, j', rfl⟩ := pos_surjective k
      simp only [unitKeys, ofKeys_pos]
      by_cases ht : t = i
      · subst ht
        have : j' ≠ j := fun e => hk (by rw [e])
        simp [this]
      · rw [hPQ t ht]
    · have := congrFun (hD _ _ he) kk
      rw [hP, hQ] at this
      exact hne this
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi3 i with rfl | rfl | rfl
  · refine key_lemma (fun _ => false) (fun t => decide (t = 0)) 0 1 0 (by
      intro t ht; simp [ht]) (by simp) (by simp [Order3]) (by simp [Order3]) ?_
    rw [le3_unit_eq _ j 0 1 rfl, le3_unit_pos _ j 0 1 (by simp) (by simp)]
    decide
  · refine key_lemma (fun _ => false) (fun t => decide (t = 1)) 1 2 2 (by
      intro t ht; simp [ht]) (by simp) (by simp [Order3]) (by simp [Order3]) ?_
    rw [le3_unit_eq _ j 1 2 rfl, le3_unit_pos _ j 1 2 (by simp) (by simp)]
    decide
  · refine key_lemma (fun _ => true) (fun t => decide (t ≠ 2)) 1 2 2 (by
      intro t ht; simp [ht]) (by simp) (by simp [Order3]) (by simp [Order3]) ?_
    rw [le3_unit_eq _ j 1 2 rfl, le3_unit_pos _ j 1 2 (by simp) (by simp)]
    decide

/-- **J4 lower bound, any `k`-wire encoding of the order type:** `3w - k ≤ size`.  For the
three-wire codes (E3 or any other injective code in three bits) this is `3w - 3`. -/
theorem order_size_ge_essential {k w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) k}
    (hD : DeterminesOrder w C) : 3 * w ≤ C.size + k :=
  size_ge_of_essential C (order_essential hD)

/-- **OPEN (J4, any encoding).** Every three-wire circuit whose outputs determine the order type
has at least `L w` gates.  Proved for `L w = 3w - 3` (`order_size_ge_essential`); the conjecture is
`L w = 3 (4w - 3)` up to sharing (data: `ORDER3(2) ∈ [9, 15]`). -/
def OrderCodeLowerOpen (L : ℕ → ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (3 * w) 3), DeterminesOrder w C → L w ≤ C.size

theorem orderCodeLower_essential : OrderCodeLowerOpen (fun w => 3 * w - 3) := fun w C h => by
  have := order_size_ge_essential h
  show 3 * w - 3 ≤ C.size
  omega

/-! ### J5: MOVE given the oracle (PLACE) -/

/-- Sorting is at least as hard as PLACE (any advice width `b`). -/
theorem job5_sort_ge_place {n w : ℕ} (b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w) (n * w))
    (hC : Sorts B2 C) : IsPlace b (sorterToPlace b C) ∧ (sorterToPlace b C).size = C.size :=
  sort_ge_place b C hC

/-- PLACE of `2^b` keys of width `b + t`: `(2^b - 1) t` gates (it contains a MUX). -/
theorem job5_mux_lower {b t : ℕ} (hb : 1 ≤ b)
    (C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t) + 2 ^ b * b) (2 ^ b * (b + t)))
    (hC : IsPlace b C) : (2 ^ b - 1) * t ≤ C.size :=
  place_ge_mux' hb C hC

/-- PLACE of two `w`-bit keys (one advice bit each): `3 (w - 1)` gates; upper `4w - 2`
(`Place2LowerOpen` is the matching conjecture). -/
theorem job5_two_lower {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w + 2 * 1) (2 * w)) (hC : IsPlace 1 C) :
    3 * (w - 1) ≤ C.size :=
  place2_lower_width hw C hC

/-- PLACE gives a permutation router of the same size. -/
theorem job5_router {n b t : ℕ}
    (C : Circuit (fullSignature 2 Bool) (n * (b + t) + n * b) (n * (b + t))) (hC : IsPlace b C) :
    IsPermutationRouter b (placeToPermutationRouter C) ∧
      (placeToPermutationRouter C).size = C.size :=
  permutationRouter_of_place C hC

/-- **OPEN (J5, three keys).** Every PLACE circuit for three `w`-bit keys with `2`-bit rank advice
has at least `L w` gates.  Nothing beyond the trivial bound is proved in Lean for `n = 3`; data
(`data/external/place/place3.md`): `PLACE(3,1) = 4`, `PLACE(3,2) ≥ 10`, upper bound `12 w - 2`
(E3 advice, explicit circuits, not formalised). -/
def Place3LowerOpen (L : ℕ → ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (3 * w + 3 * 2) (3 * w)), IsPlace 2 C → L w ≤ C.size

/-! ### J6: min / median / max alone -/

/-- `C` outputs a key of minimal value. -/
def ComputesMin {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) w) : Prop :=
  ∀ x, ∃ i : Fin n, (∀ k, val (key x i) ≤ val (key x k)) ∧ (fun j => C.eval B2 x j) = key x i

theorem min_essential {n w : ℕ} {C : Circuit (fullSignature 2 Bool) (n * w) w}
    (hC : ComputesMin C) (p : Fin (n * w)) : EssentialAt (C.eval B2) p := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  refine ⟨unitKeys (fun _ => true) j, unitKeys (fun t => decide (t ≠ i)) j, ?_, fun he => ?_⟩
  · intro k hk
    obtain ⟨t, j', rfl⟩ := pos_surjective k
    simp only [unitKeys, ofKeys_pos]
    by_cases ht : t = i
    · subst ht
      have : j' ≠ j := fun e => hk (by rw [e])
      simp [this]
    · simp [ht]
  · obtain ⟨a, ha, ea⟩ := hC (unitKeys (fun _ => true) j)
    obtain ⟨b, hb, eb⟩ := hC (unitKeys (fun t => decide (t ≠ i)) j)
    have h1 := hb i
    have h0 := val_key_unitKeys_zero (fun t : Fin n => decide (t ≠ i)) j i (by simp)
    have h2 := val_key_unitKeys_pos (fun _ : Fin n => true) j a rfl
    have e : key (unitKeys (fun _ => true) j) a = key (unitKeys (fun t => decide (t ≠ i)) j) b := by
      rw [← ea, ← eb]
      funext j'; exact congrFun he j'
    rw [e] at h2
    have h3 := hb i
    omega

/-- **J6, min alone: `(n - 1) w` gates** (all `n w` inputs are essential; `w` outputs). -/
theorem min_size_ge {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) w) (h : ComputesMin C) :
    (n - 1) * w ≤ C.size := by
  have := size_ge_of_essential C (min_essential h)
  have e : n * w = (n - 1) * w + w ∨ n = 0 := by
    rcases n with _ | n
    · right; rfl
    · left; simp [Nat.succ_mul]
  rcases e with h' | h'
  · omega
  · subst h'; simp

/-- **J6, max alone: `(n - 1) w`** (restated from `Max`). -/
theorem max_size_ge' {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) w)
    (h : Max.ComputesMax B2 C) : (n - 1) * w ≤ C.size :=
  Max.max_size_ge C h

/-- `C` outputs a median key of three keys: a key with another key below (or equal) and another
above (or equal). -/
def ComputesMedian3 {w : ℕ} (C : Circuit (fullSignature 2 Bool) (3 * w) w) : Prop :=
  ∀ x, ∃ i : Fin 3, (∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ val (key x j) ≤ val (key x i) ∧
      val (key x i) ≤ val (key x k)) ∧ (fun l => C.eval B2 x l) = key x i

/-- **OPEN (J6, median alone).** Every median circuit of three `w`-bit keys has at least `L w`
gates.  The input-support argument should give `L w = 2w` (all `3 w` inputs are essential, `w`
outputs); it is not formalised here.  Data: exact `4` at `w = 1`, `≥ 8` at `w = 2`. -/
def MedianLowerOpen (L : ℕ → ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (3 * w) w), ComputesMedian3 C → L w ≤ C.size

/-! ### J7: full sort -/

theorem job7_lower_six {w : ℕ} (hw : 2 ≤ w) (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w))
    (hC : Sorts B2 C) : 6 * w ≤ C.size :=
  three_key_size_6w hw C hC

theorem job7_lower_seven {w : ℕ} (hw : 3 ≤ w) (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w))
    (hC : Sorts B2 C) : 7 * w - 1 ≤ C.size :=
  three_key_size_best hw C hC

/-- The class measure `N`: every family containing the outputs of a three-key sorter has at least
`7w - 1` classes (`w ≥ 3`). -/
theorem job7_class_seven {w : ℕ} (hw : 3 ≤ w) : SortFamBound 3 w (7 * w - 1) :=
  Nand.sortFamBound_three_seven hw

theorem job7_class_six {w : ℕ} (hw : 2 ≤ w) : SortFamBound 3 w (6 * w) :=
  sortFamBound_three_6w hw

/-- The 50-gate sorter of three 3-bit keys. -/
theorem job7_upper_three :
    ∃ C : Circuit (fullSignature 2 Bool) (3 * 3) (3 * 3), Sorts B2 C ∧ C.size = 50 :=
  ⟨NewUpper.sort33, NewUpper.sort33_correct, NewUpper.sort33_size⟩

/-! ### No-overlap target -/

/-- **OPEN.**  `SORT ≥ J4 + J5 - σ(w)`: if `L4` lower-bounds every three-wire order-type circuit and
`L5` lower-bounds every PLACE circuit (rank advice), then every three-key `B₂` sorter has at least
`L4 w + L5 w - σ w` gates.  `σ` is the allowed sharing: the per-bit `a_j ⊕ b_j` layers serve both the
comparators and the conditional swaps, so `σ` cannot be `0`; the best known circuits need
`σ(w) ≥ 3w + 1` (`data/core/JOBS.md`).  (Advice encodings differ from the comparison bits by an
additive constant, absorbed into `σ`.) -/
def JobNoOverlapOpen (L4 L5 σ : ℕ → ℕ) : Prop :=
  ∀ w, 1 ≤ w →
    (∀ C : Circuit (fullSignature 2 Bool) (3 * w) 3, DeterminesOrder w C → L4 w ≤ C.size) →
    (∀ C : Circuit (fullSignature 2 Bool) (3 * w + 3 * 2) (3 * w), IsPlace 2 C → L5 w ≤ C.size) →
    ∀ S : Circuit (fullSignature 2 Bool) (3 * w) (3 * w), Sorts B2 S → L4 w + L5 w - σ w ≤ S.size

/-- The trivial instance: `σ = L4` (sorting contains PLACE). -/
theorem jobNoOverlap_trivial (L4 L5 : ℕ → ℕ) : JobNoOverlapOpen L4 L5 L4 := by
  intro w _ _ h5 S hS
  have := sorter_lower_of_place_lower (n := 3) (w := w) 2 (L5 w) h5 S hS
  omega


/-! ### (1) Sharing cap needed -/

/-- Parametric no-overlap statement: every three-key `B₂` sorter of width `w ≥ 1` has
`size + σ w ≥ L4 w + L5 w` (the lower bounds `L4`, `L5` are baked into the bound, not assumed). -/
def JobNoOverlapParam (L4 L5 σ : ℕ → ℕ) : Prop :=
  ∀ w, 1 ≤ w → ∀ S : Circuit (fullSignature 2 Bool) (3 * w) (3 * w), Sorts B2 S →
    L4 w + L5 w ≤ S.size + σ w

/-- The parametric form gives the existing open Prop. -/
theorem jobNoOverlapOpen_of_param {L4 L5 σ : ℕ → ℕ} (h : JobNoOverlapParam L4 L5 σ) :
    JobNoOverlapOpen L4 L5 σ := by
  intro w hw _ _ S hS
  have := h w hw S hS
  omega

/-- The existing open Prop plus the two lower bounds gives the parametric form. -/
theorem jobNoOverlapParam_of_open {L4 L5 σ : ℕ → ℕ} (h : JobNoOverlapOpen L4 L5 σ)
    (h4 : OrderCodeLowerOpen L4) (h5 : Place3LowerOpen L5) : JobNoOverlapParam L4 L5 σ := by
  intro w hw S hS
  have := h w hw (fun C hC => h4 w C hC) (fun C hC => h5 w C hC) S hS
  omega

/-- **Sharing cap needed.**  If every sorter has `size + σ ≥ L4 + L5` and
`8w - 4 + σ w ≤ L4 w + L5 w`, then the `8w - 5` checker is strictly smaller than every sorter. -/
theorem strictSeparation_of_sharing {L4 L5 σ : ℕ → ℕ} (h : JobNoOverlapParam L4 L5 σ)
    {w : ℕ} (hw : 1 ≤ w) (hcap : 8 * w - 4 + σ w ≤ L4 w + L5 w) : StrictSeparation 3 w := by
  obtain ⟨K, hK, hs⟩ := job3_upper hw
  refine ⟨K, hK, fun S hS => ?_⟩
  have := h w hw S hS
  omega

/-- Corollary at the believed values `L4 = 12w - 9`, `L5 = 12w - 2`: any `σ w < 16w - 6` separates. -/
theorem separation_of_sharing_cap {σ : ℕ → ℕ}
    (h4 : OrderCodeLowerOpen (fun w => 12 * w - 9)) (h5 : Place3LowerOpen (fun w => 12 * w - 2))
    (hno : JobNoOverlapOpen (fun w => 12 * w - 9) (fun w => 12 * w - 2) σ)
    {w : ℕ} (hw : 1 ≤ w) (hσ : σ w < 16 * w - 6) : StrictSeparation 3 w :=
  strictSeparation_of_sharing (jobNoOverlapParam_of_open hno h4 h5) hw (by omega)

/-- Converse (arithmetic): a sorter of size `≤ U w` forces `σ w ≥ L4 w + L5 w - U w`. -/
theorem sharing_ge_of_sorter {L4 L5 σ : ℕ → ℕ} (h : JobNoOverlapParam L4 L5 σ) {w U : ℕ}
    (hw : 1 ≤ w) (S : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hS : Sorts B2 S)
    (hU : S.size ≤ U) : L4 w + L5 w ≤ U + σ w := by
  have := h w hw S hS
  omega

/-- With `L4 = 12w - 9`, `L5 = 12w - 2` and a sorter of size `≤ 21w - 12`, any valid `σ` has
`σ w ≥ 3w + 1`. -/
theorem sharing_ge_three_w_add_one {σ : ℕ → ℕ}
    (h : JobNoOverlapParam (fun w => 12 * w - 9) (fun w => 12 * w - 2) σ) {w : ℕ} (hw : 1 ≤ w)
    (S : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hS : Sorts B2 S)
    (hU : S.size ≤ 21 * w - 12) : 3 * w + 1 ≤ σ w := by
  have := sharing_ge_of_sorter h hw S hS hU
  omega

end JobCosts

#print axioms JobCosts.eq_exact
#print axioms JobCosts.order_size_ge_essential
#print axioms JobCosts.order3_to_cmp
#print axioms JobCosts.min_size_ge
#print axioms JobCosts.jobNoOverlap_trivial
#print axioms JobCosts.job7_upper_three
#print axioms JobCosts.job3_upper
#print axioms JobCosts.job2_u2_lower
#print axioms JobCosts.orderCodeLower_essential
#print axioms JobCosts.strictSeparation_of_sharing
#print axioms JobCosts.separation_of_sharing_cap
#print axioms JobCosts.sharing_ge_three_w_add_one

end SortVsCheck
