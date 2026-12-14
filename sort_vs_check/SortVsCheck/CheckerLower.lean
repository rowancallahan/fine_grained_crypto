module

public import SortVsCheck.Checker
public import SortVsCheck.Trivial
public import SortVsCheck.Threshold
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Boolean.FullBinaryGateElimination

/-!
# Lower bounds for sortedness checkers

* **(A)** `checker_size_ge` (`B₂`) and `checker_size_ge_of_fanIn` (any fan-in-2 basis): a checker
  for `n ≥ 2` keys of `w` bits has at least `n * w - 1` gates, because every input bit is
  essential (`sortedKeys_essential`).
* **(B)** one-bit keys. One-bit sortedness `oneBit n` ("the input is `0^a 1^b`") does satisfy
  Schnorr's pair condition for `n ≥ 3` (`threeDistinctPair_oneBit`), but the family is not closed
  under restrictions: fixing bit `0` to `1` gives an AND, which has only two subfunctions on a
  pair (`not_threeDistinctPair_oneBit_restrict`). Hence Schnorr's theorem
  `two_mul_sub_three_le_size_of_threeDistinctPair` cannot be applied for `n ≥ 4`
  (`schnorr_hypotheses_fail`). For `n = 3` its restriction hypothesis is vacuous and it gives the
  exact value `3` (`one_bit_checker_three`, `one_bit_checker_exact_three`); `n = 2` is exact too
  (`one_bit_checker_exact_two`).
  **OPEN**: `OneBitCheckerTarget n`, the bound `2 * n - 3` for `n ≥ 4`. The best bound proved for
  general `n` is `n - 1` (`one_bit_checker_size_ge`). `one_bit_checker_exact_of_target` gives the
  exact-value statement conditional on the target.
* **(C)** two keys of `w` bits. **OPEN**: `TwoKeyCheckerTarget w`, the bound `4 * w - 3`, proved
  for `w = 1` only. The best bound proved is `2 * w - 1` (`two_key_checker_size_ge`).

No `sorry` is used: the open bounds are `Prop`-valued definitions, not theorems.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-! ## (A) Every input bit is essential -/

theorem val_pos_of_true : ∀ {w : ℕ} (b : Fin w → Bool) (j : Fin w), b j = true → 0 < val b
  | 0, _, j, _ => j.elim0
  | w + 1, b, j, h => by
    simp only [val]
    induction j using Fin.lastCases with
    | last => rw [h]; simp
    | cast j =>
      have := val_pos_of_true (fun j : Fin w => b j.castSucc) j h
      omega

/-- The input in which key `t` is the unit vector `e_j` when `P t`, and zero otherwise. -/
def unitKeys {n w : ℕ} (P : Fin n → Bool) (j : Fin w) : Fin (n * w) → Bool :=
  ofKeys fun t j' => P t && decide (j' = j)

theorem val_key_unitKeys_pos {n w : ℕ} (P : Fin n → Bool) (j : Fin w) (t : Fin n)
    (h : P t = true) : 0 < val (key (unitKeys P j) t) :=
  val_pos_of_true _ j (by simp [unitKeys, h])

theorem val_key_unitKeys_zero {n w : ℕ} (P : Fin n → Bool) (j : Fin w) (t : Fin n)
    (h : P t = false) : val (key (unitKeys P j) t) = 0 := by
  have : key (unitKeys P j) t = fun _ => false := by
    funext j'; simp [unitKeys, h]
  rw [this, val_const_false]

/-- Every input bit of a sortedness predicate on `n ≥ 2` keys is essential. -/
theorem sortedKeys_essential {n w : ℕ} (hn : 2 ≤ n) (p : Fin (n * w)) :
    ∃ x y : Fin (n * w) → Bool, (∀ k, k ≠ p → x k = y k) ∧ ¬(SortedKeys x ↔ SortedKeys y) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  by_cases hi : (i : ℕ) + 1 < n
  · -- all keys zero, against key `i` equal to `e_j`
    refine ⟨unitKeys (fun _ => false) j, unitKeys (fun t => decide (t = i)) j, ?_, ?_⟩
    · intro k hk
      obtain ⟨t, j', rfl⟩ := pos_surjective k
      simp only [unitKeys, ofKeys_pos, Bool.false_and]
      by_cases ht : t = i
      · subst ht
        have : j' ≠ j := fun e => hk (by rw [e])
        simp [this]
      · simp [ht]
    · intro hiff
      have hs : SortedKeys (unitKeys (n := n) (fun _ => false) j) := fun a b _ => by
        rw [val_key_unitKeys_zero _ _ _ rfl]; exact Nat.zero_le _
      have h2 := hiff.1 hs i ⟨i + 1, hi⟩ (by simp [Fin.le_def])
      have h3 := val_key_unitKeys_pos (fun t => decide (t = i)) j i (by simp)
      have h4 := val_key_unitKeys_zero (fun t : Fin n => decide (t = i)) j ⟨i + 1, hi⟩
        (by simp [Fin.ext_iff])
      omega
  · -- `i` is the last key: only key `i - 1` is `e_j`, against keys `i - 1` and `i` are `e_j`
    have hi1 : 1 ≤ (i : ℕ) := by have := i.isLt; omega
    refine ⟨unitKeys (fun t => decide ((t : ℕ) + 1 = i)) j,
      unitKeys (fun t => decide ((i : ℕ) ≤ t + 1)) j, ?_, ?_⟩
    · intro k hk
      obtain ⟨t, j', rfl⟩ := pos_surjective k
      simp only [unitKeys, ofKeys_pos]
      by_cases ht : t = i
      · subst ht
        have : j' ≠ j := fun e => hk (by rw [e])
        simp [this]
      · have hti : (t : ℕ) ≠ i := fun e => ht (Fin.ext e)
        have htn := t.isLt
        have : ((t : ℕ) + 1 = i) ↔ ((i : ℕ) ≤ t + 1) := by omega
        simp [this]
    · intro hiff
      have hs : SortedKeys (unitKeys (n := n) (fun t => decide ((i : ℕ) ≤ t + 1)) j) := by
        intro a b hab
        by_cases ha : (i : ℕ) ≤ a + 1
        · have hb : (i : ℕ) ≤ b + 1 := by have : (a : ℕ) ≤ b := hab; omega
          have e : key (unitKeys (n := n) (fun t => decide ((i : ℕ) ≤ t + 1)) j) a =
              key (unitKeys (n := n) (fun t => decide ((i : ℕ) ≤ t + 1)) j) b := by
            funext j'; simp [unitKeys, key, ha, hb]
          rw [e]
        · rw [val_key_unitKeys_zero _ _ _ (by simpa using ha)]; exact Nat.zero_le _
      have h2 := hiff.2 hs ⟨i - 1, by omega⟩ i (by simp [Fin.le_def])
      have h3 := val_key_unitKeys_pos (n := n) (fun t => decide ((t : ℕ) + 1 = i)) j
        ⟨i - 1, by omega⟩ (by simp; omega)
      have h4 := val_key_unitKeys_zero (n := n) (fun t => decide ((t : ℕ) + 1 = i)) j i (by simp)
      omega

universe v

/-- **(A), any fan-in-2 basis.** A sortedness checker for `n ≥ 2` keys of `w` bits has at least
`n * w - 1` gates. -/
theorem checker_size_ge_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool) {n w : ℕ}
    (hn : 2 ≤ n) (C : Circuit σ (n * w) 1) (hC : C.FanInAtMost 2) (h : ChecksSorted I C) :
    n * w - 1 ≤ C.size := by
  have hb := C.essential_le_size (interpretation := I) (target := C.eval I)
    (selected := Finset.univ) (fun _ => rfl) (fun p _ => ?_) hC
  · simp only [Finset.card_univ, Fintype.card_fin] at hb
    omega
  · obtain ⟨x, y, hxy, hne⟩ := sortedKeys_essential hn p
    refine ⟨x, y, hxy, fun he => hne ?_⟩
    rw [← h x, ← h y, he]

/-- **(A) in `B₂`.** A sortedness checker for `n ≥ 2` keys of `w` bits has at least `n * w - 1`
gates. -/
theorem checker_size_ge {n w : ℕ} (hn : 2 ≤ n) (C : Circuit (fullSignature 2 Bool) (n * w) 1)
    (h : ChecksSorted B2 C) : n * w - 1 ≤ C.size :=
  checker_size_ge_of_fanIn B2 hn C (fanInAtMost_two_full C.program) h

/-! ## (B) One-bit keys and Schnorr's `Q_{2,3}` condition -/

/-- One-bit sortedness as a Boolean function of `n` bits: the input is `0^a 1^b`. -/
def oneBit (n : ℕ) : Cslib.BooleanFunction n :=
  fun x => decide (∀ i j : Fin n, i < j → x i = true → x j = true)

theorem oneBit_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    oneBit n x = true ↔ ∀ i j : Fin n, i < j → x i = true → x j = true := by
  simp [oneBit]

theorem oneBit_eq_false_of {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (hij : i < j)
    (hi : x i = true) (hj : x j = false) : oneBit n x = false := by
  rw [← Bool.not_eq_true, oneBit_eq_true_iff]
  intro h
  rw [h i j hij hi] at hj
  exact Bool.noConfusion hj

theorem val_key_one {n : ℕ} (x : Fin (n * 1) → Bool) (i : Fin n) :
    val (key x i) = (x (pos i 0)).toNat := by
  simp [val, key]

/-- For one-bit keys, `SortedKeys` is `oneBit`. -/
theorem sortedKeys_one_iff {n : ℕ} (x : Fin (n * 1) → Bool) :
    SortedKeys x ↔ oneBit (n * 1) x = true := by
  rw [oneBit_eq_true_iff]
  constructor
  · intro hs p q hpq hp
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    obtain ⟨i', j', rfl⟩ := pos_surjective q
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : j' = 0 := Subsingleton.elim _ _
    have hii : i ≤ i' := by
      have : (pos i (0 : Fin 1) : ℕ) < pos i' (0 : Fin 1) := hpq
      simp only [pos] at this
      rw [Fin.le_def]; omega
    have := hs i i' hii
    rw [val_key_one, val_key_one, hp] at this
    revert this
    cases x (pos i' 0) <;> simp
  · intro h i i' hii
    rw [val_key_one, val_key_one]
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · have hpq : pos i (0 : Fin 1) < pos i' (0 : Fin 1) := by
        rw [Fin.lt_def]; simp only [pos]; have : (i : ℕ) < i' := hlt; omega
      have := h _ _ hpq
      revert this
      cases x (pos i 0) <;> cases x (pos i' 0) <;> simp

open Cslib.Circuits.Boolean Function

/-- The three pair-restrictions `(1,0)`, `(0,0)`, `(1,1)` of one-bit sortedness at positions
`lo < hi` are pairwise distinct when there is a third position. -/
theorem oneBit_pair_facts {n : ℕ} (hn : 3 ≤ n) (lo hi : Fin n) (h : lo < hi) :
    (∀ x, oneBit n (update (update x lo true) hi false) = false) ∧
    oneBit n (update (update (fun _ => false) lo false) hi false) = true ∧
    oneBit n (update (update (fun _ => true) lo true) hi true) = true ∧
    ∃ x, oneBit n (update (update x lo false) hi false) ≠
      oneBit n (update (update x lo true) hi true) := by
  have hne : lo ≠ hi := ne_of_lt h
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · exact oneBit_eq_false_of _ lo hi h (by simp [update_of_ne hne]) (by simp)
  · rw [oneBit_eq_true_iff]
    intro i j _ hi'
    exfalso
    revert hi'
    simp [update_apply]
  · rw [oneBit_eq_true_iff]
    intro i j _ _
    simp [update_apply]
  · have hk : ∃ k : Fin n, k ≠ lo ∧ k ≠ hi := by
      by_contra hc
      push Not at hc
      have h0 := hc ⟨0, by omega⟩
      have h1 := hc ⟨1, by omega⟩
      have h2 := hc ⟨2, by omega⟩
      simp only [Fin.ext_iff, ne_eq] at h0 h1 h2
      omega
    obtain ⟨k, hkl, hkh⟩ := hk
    rcases lt_or_gt_of_ne hkh with hlt | hgt
    · -- `k < hi`: all ones elsewhere
      refine ⟨fun _ => true, ?_⟩
      have e1 : oneBit n (update (update (fun _ => true) lo false) hi false) = false :=
        oneBit_eq_false_of _ k hi hlt (by simp [update_of_ne hkl, update_of_ne hkh]) (by simp)
      have e2 : oneBit n (update (update (fun _ => true) lo true) hi true) = true := by
        rw [oneBit_eq_true_iff]; intro i j _ _; simp [update_apply]
      rw [e1, e2]; simp
    · -- `hi < k`: all zeros elsewhere
      refine ⟨fun _ => false, ?_⟩
      have e1 : oneBit n (update (update (fun _ => false) lo false) hi false) = true := by
        rw [oneBit_eq_true_iff]; intro i j _ hi'; exfalso; revert hi'; simp [update_apply]
      have e2 : oneBit n (update (update (fun _ => false) lo true) hi true) = false :=
        oneBit_eq_false_of _ lo k (h.trans hgt) (by simp [update_of_ne hne])
          (by simp [update_of_ne hkl, update_of_ne hkh])
      rw [e1, e2]; simp

/-- One-bit sortedness on `n ≥ 3` bits satisfies Schnorr's pair condition: every pair of
variables has at least three distinct subfunctions. -/
theorem threeDistinctPair_oneBit {n : ℕ} (hn : 3 ≤ n) : ThreeDistinctPair (oneBit n) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨f1, f2, f3, x, hx⟩ := oneBit_pair_facts hn i j h
    refine ⟨![(true, false), (false, false), (true, true)], fun a b hab => ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · refine ⟨fun _ => false, ?_⟩
      show oneBit n (update (update (fun _ => false) i true) j false) ≠ oneBit n (update (update (fun _ => false) i false) j false)
      rw [f1, f2]; simp
    · refine ⟨fun _ => true, ?_⟩
      show oneBit n (update (update (fun _ => true) i true) j false) ≠ oneBit n (update (update (fun _ => true) i true) j true)
      rw [f1, f3]; simp
    · refine ⟨fun _ => false, ?_⟩
      show oneBit n (update (update (fun _ => false) i false) j false) ≠ oneBit n (update (update (fun _ => false) i true) j false)
      rw [f2, f1]; simp
    · exact absurd rfl hab
    · refine ⟨x, ?_⟩
      show oneBit n (update (update (x) i false) j false) ≠ oneBit n (update (update (x) i true) j true)
      exact hx
    · refine ⟨fun _ => true, ?_⟩
      show oneBit n (update (update (fun _ => true) i true) j true) ≠ oneBit n (update (update (fun _ => true) i true) j false)
      rw [f3, f1]; simp
    · refine ⟨x, ?_⟩
      show oneBit n (update (update (x) i true) j true) ≠ oneBit n (update (update (x) i false) j false)
      exact hx.symm
    · exact absurd rfl hab
  · obtain ⟨f1, f2, f3, x, hx⟩ := oneBit_pair_facts hn j i h
    have hc : ∀ (y : Fin n → Bool) (a b : Bool),
        update (update y i a) j b = update (update y j b) i a := fun y a b =>
      update_comm hij a b y
    refine ⟨![(false, true), (false, false), (true, true)], fun a b hab => ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · refine ⟨fun _ => false, ?_⟩
      show oneBit n (update (update (fun _ => false) i false) j true) ≠ oneBit n (update (update (fun _ => false) i false) j false)
      rw [hc, hc, f1, f2]; simp
    · refine ⟨fun _ => true, ?_⟩
      show oneBit n (update (update (fun _ => true) i false) j true) ≠ oneBit n (update (update (fun _ => true) i true) j true)
      rw [hc, hc, f1, f3]; simp
    · refine ⟨fun _ => false, ?_⟩
      show oneBit n (update (update (fun _ => false) i false) j false) ≠ oneBit n (update (update (fun _ => false) i false) j true)
      rw [hc, hc, f2, f1]; simp
    · exact absurd rfl hab
    · refine ⟨x, ?_⟩
      show oneBit n (update (update (x) i false) j false) ≠ oneBit n (update (update (x) i true) j true)
      rw [hc, hc]; exact hx
    · refine ⟨fun _ => true, ?_⟩
      show oneBit n (update (update (fun _ => true) i true) j true) ≠ oneBit n (update (update (fun _ => true) i false) j true)
      rw [hc, hc, f3, f1]; simp
    · refine ⟨x, ?_⟩
      show oneBit n (update (update (x) i true) j true) ≠ oneBit n (update (update (x) i false) j false)
      rw [hc, hc]; exact hx.symm
    · exact absurd rfl hab

/-- Fixing the first bit of one-bit sortedness to `1` leaves the AND of the other bits. -/
theorem oneBit_insertNth_zero_true {m : ℕ} (y : Fin m → Bool)
    (h : oneBit (m + 1) (Fin.insertNth 0 true y) = true) (k : Fin m) : y k = true := by
  rw [oneBit_eq_true_iff] at h
  have := h 0 k.succ (Fin.succ_pos k) (by simp)
  simpa using this

/-- **Schnorr's hypothesis fails on a restriction.** One-bit sortedness with its first bit fixed
to `1` (the AND of the remaining `m ≥ 2` bits) has only two subfunctions on the pair of
variables `(0, 1)`. -/
theorem not_threeDistinctPair_oneBit_restrict {m : ℕ} (hm : 2 ≤ m) :
    ¬ThreeDistinctPair (fun y : Cslib.BitString m => oneBit (m + 1) (Fin.insertNth 0 true y)) := by
  intro H
  have hij : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨p, hp⟩ := H ⟨0, by omega⟩ (Finset.mem_univ _) ⟨1, by omega⟩ (Finset.mem_univ _) hij
  have key1 : ∀ u : Bool × Bool, u ≠ (true, true) → ∀ x,
      setPair (fun y : Cslib.BitString m => oneBit (m + 1) (Fin.insertNth 0 true y))
        ⟨0, by omega⟩ ⟨1, by omega⟩ u x = false := by
    intro u hu x
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have h0 := oneBit_insertNth_zero_true _ hne ⟨0, by omega⟩
    have h1 := oneBit_insertNth_zero_true _ hne ⟨1, by omega⟩
    rw [update_of_ne hij, update_self] at h0
    rw [update_self] at h1
    exact hu (Prod.ext h0 h1)
  have same : ∀ a b : Fin 3, a ≠ b → p a ≠ p b := by
    intro a b hab he
    obtain ⟨x, hx⟩ := hp hab
    exact hx (by rw [he])
  have both : ∀ a b : Fin 3, a ≠ b → p a ≠ (true, true) → p b ≠ (true, true) → False := by
    intro a b hab ha hb
    obtain ⟨x, hx⟩ := hp hab
    exact hx (by rw [key1 _ ha, key1 _ hb])
  by_cases h0 : p 0 = (true, true) <;> by_cases h1 : p 1 = (true, true) <;>
    by_cases h2 : p 2 = (true, true)
  · exact same 0 1 (by decide) (h0.trans h1.symm)
  · exact same 0 1 (by decide) (h0.trans h1.symm)
  · exact same 0 2 (by decide) (h0.trans h2.symm)
  · exact both 1 2 (by decide) h1 h2
  · exact same 1 2 (by decide) (h1.trans h2.symm)
  · exact both 0 2 (by decide) h0 h2
  · exact both 0 1 (by decide) h0 h1
  · exact both 0 1 (by decide) h0 h1

/-- **Schnorr's theorem does not apply to one-bit sortedness on `n ≥ 4` bits.** No family `P`
satisfies the two hypotheses of `two_mul_sub_three_le_size_of_threeDistinctPair` (every member on
`≥ 3` bits has three subfunctions on every pair; closed under fixing one bit) and contains
`oneBit n`: fixing bit `0` to `1` gives an AND. -/
theorem schnorr_hypotheses_fail {n : ℕ} (hn : 4 ≤ n) :
    ¬∃ P : ∀ m : ℕ, Cslib.BooleanFunction m → Prop,
      (∀ m, 3 ≤ m → ∀ f : Cslib.BooleanFunction m, P m f → ThreeDistinctPair f) ∧
      (∀ m, 3 ≤ m → ∀ f : Cslib.BooleanFunction (m + 1), P (m + 1) f →
        ∀ (i : Fin (m + 1)) (b : Bool), P m (fun y => f (Fin.insertNth i b y))) ∧
      P n (oneBit n) := by
  rintro ⟨P, hThree, hRestr, hP⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact not_threeDistinctPair_oneBit_restrict (by omega)
    (hThree m (by omega) _ (hRestr m (by omega) _ hP 0 true))

/-- **(B) for `n = 3`**, by Schnorr's theorem (whose restriction hypothesis is vacuous on three
bits): a `B₂` checker for three one-bit keys has at least `3 = 2 * 3 - 3` gates. -/
theorem one_bit_checker_three (C : Circuit (fullSignature 2 Bool) (3 * 1) 1)
    (h : ChecksSorted B2 C) : 3 ≤ C.size := by
  have key := two_mul_sub_three_le_size_of_threeDistinctPair
    (fun {m} f => m = 3 ∧ ThreeDistinctPair f) (@fun m _ f hf => hf.2)
    (@fun m hm f hf => absurd hf.1 (by omega)) (n := 3 * 1) (by norm_num) (f := oneBit (3 * 1))
    ⟨rfl, threeDistinctPair_oneBit (by norm_num)⟩ C ⟨false, fun x => ?_⟩
  · simpa using key
  · rw [Bool.xor_false, Bool.eq_iff_iff]
    exact (h x).trans (sortedKeys_one_iff x)

/-- **(B), general `n`: the best bound proved here** is the essential-variable bound `n - 1`.
The target `2 * n - 3` is `OneBitCheckerTarget n` below; it is proved only for `n ≤ 3`. -/
theorem one_bit_checker_size_ge {n : ℕ} (hn : 2 ≤ n)
    (C : Circuit (fullSignature 2 Bool) (n * 1) 1) (h : ChecksSorted B2 C) : n - 1 ≤ C.size := by
  simpa using checker_size_ge hn C h

/-- **OPEN target (B)**: every `B₂` checker for `n` one-bit keys has at least `2 * n - 3` gates.
This is a `Prop`, not a theorem: it is proved below for `n = 2` and `n = 3` only. -/
def OneBitCheckerTarget (n : ℕ) : Prop :=
  ∀ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C → 2 * n - 3 ≤ C.size

theorem oneBitCheckerTarget_two : OneBitCheckerTarget 2 := fun C h => by
  simpa using checker_size_ge (n := 2) (w := 1) le_rfl C h

theorem oneBitCheckerTarget_three : OneBitCheckerTarget 3 := fun C h => by
  simpa using one_bit_checker_three C h

/-- **Exact value, conditional on the open target.** For `n ≥ 2`, if the `2 * n - 3` lower bound
holds then the minimum size of a `B₂` checker for `n` one-bit keys is exactly `2 * n - 3`. -/
theorem one_bit_checker_exact_of_target {n : ℕ} (hn : 2 ≤ n) (ht : OneBitCheckerTarget n) :
    (∃ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 2 * n - 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C → 2 * n - 3 ≤ C.size) := by
  refine ⟨?_, ht⟩
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (w := 1) hn le_rfl
  exact ⟨C, hC, hs.trans (by omega)⟩

/-- **Exact value for `n = 2`**: one gate. -/
theorem one_bit_checker_exact_two :
    (∃ C : Circuit (fullSignature 2 Bool) (2 * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 1) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (2 * 1) 1, ChecksSorted B2 C → 1 ≤ C.size) :=
  one_bit_checker_exact_of_target le_rfl oneBitCheckerTarget_two

/-- **Exact value for `n = 3`**: three gates. -/
theorem one_bit_checker_exact_three :
    (∃ C : Circuit (fullSignature 2 Bool) (3 * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (3 * 1) 1, ChecksSorted B2 C → 3 ≤ C.size) :=
  one_bit_checker_exact_of_target (by norm_num) oneBitCheckerTarget_three

/-! ## (C) Two keys of `w` bits -/

/-- **(C), the best bound proved here**: comparing two `w`-bit keys needs `2 * w - 1` gates (the
essential-variable bound). The target `4 * w - 3` is `TwoKeyCheckerTarget w` below. -/
theorem two_key_checker_size_ge {w : ℕ} (C : Circuit (fullSignature 2 Bool) (2 * w) 1)
    (h : ChecksSorted B2 C) : 2 * w - 1 ≤ C.size :=
  checker_size_ge le_rfl C h

/-- **OPEN target (C)**: every `B₂` checker for two `w`-bit keys has at least `4 * w - 3` gates.
This is a `Prop`, not a theorem: it is proved below for `w = 1` only. -/
def TwoKeyCheckerTarget (w : ℕ) : Prop :=
  ∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 C → 4 * w - 3 ≤ C.size

theorem twoKeyCheckerTarget_one : TwoKeyCheckerTarget 1 := fun C h => by
  simpa using two_key_checker_size_ge C h

/-- If the open target holds, `4 * w - 3` is the exact size of a two-key checker. -/
theorem two_key_checker_exact_of_target {w : ℕ} (hw : 1 ≤ w) (ht : TwoKeyCheckerTarget w) :
    (∃ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 C ∧ C.size ≤ 4 * w - 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 C → 4 * w - 3 ≤ C.size) := by
  refine ⟨?_, ht⟩
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := 2) (w := w) le_rfl hw
  exact ⟨C, hC, hs.trans (by omega)⟩

end SortVsCheck
