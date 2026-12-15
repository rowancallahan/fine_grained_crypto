module

public import SortVsCheck.LongKey

/-!
# Two regimes for sorting `n` keys of `w` bits in `B₂` (helper file, not imported by the root)

(A) SHORT keys: counting / radix, no comparisons, about `n w²` (Koucký–Král, Asharov–Lin–Shi).
(B) LONG keys: comparator networks, `Θ(n w log n)` with AKS, `Θ(n w log² n)` with Batcher.

**Proved here (arithmetic only, about explicit upper-bound FORMULAS, not about circuits):**
the Batcher odd-even comparator count closed form, the checker count `4nw - 2n - 4w + 1`,
`checker ≤ network` for every `n = 2^p ≥ 2`, `w ≥ 1`, and a few numeric crossover facts for the
plain bucket model.  The bucket model uses `T(n) = 7n` for the 1-bit sorter (measured 6.9n in
`data/machine/bucket.md`); the comparator cost table `2, 9, 17, 24, ...` is the repo's measured
`7w - 4` (for `w ≥ 3`); both are MODEL numbers, labelled as such.

**OPEN (named Props, nothing proved about circuits):** `CountingOptimalOpen`,
`NetworkOptimalOpen`, `SortUnifiedOpen`.  See `data/core/REGIMES.md`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-! ## Explicit upper-bound formulas (models) -/

/-- Comparators of Batcher's odd-even MERGE of two sorted lists of `2^(q)` keys each (`n = 2^(q+1)`). -/
def oemMerge : ℕ → ℕ
  | 0 => 1
  | q + 1 => 2 * oemMerge q + (2 ^ (q + 1) - 1)

/-- Comparators of Batcher's odd-even merge SORT of `n = 2^p` keys. -/
def oemSort : ℕ → ℕ
  | 0 => 0
  | p + 1 => 2 * oemSort p + oemMerge p

theorem oemMerge_closed (q : ℕ) : oemMerge q = q * 2 ^ q + 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : 1 ≤ 2 ^ (q + 1) := Nat.one_le_two_pow
    simp only [oemMerge, ih]
    have : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    rw [this] at h1 ⊢
    zify [h1]
    ring

/-- Closed form `S(p) = (p² - p + 4) 2^(p-2) - 1`, stated without subtraction:
`4 (S p + 1) + p 2^p = (p² + 4) 2^p`. -/
theorem oemSort_closed (p : ℕ) : 4 * (oemSort p + 1) + p * 2 ^ p = (p * p + 4) * 2 ^ p := by
  induction p with
  | zero => simp [oemSort]
  | succ p ih =>
    simp only [oemSort, oemMerge_closed]
    have : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
    rw [this]
    nlinarith [ih]

example : oemSort 1 = 1 ∧ oemSort 2 = 5 ∧ oemSort 3 = 19 ∧ oemSort 4 = 63 ∧
    oemSort 5 = 191 ∧ oemSort 8 = 3839 := by decide

/-- Comparator (min,max) cost in `B₂`: measured `2, 9` for `w = 1, 2` and the repo's `7w - 4`
for `w ≥ 3` (verified circuits `w = 3..6`; `7w - 3` ripple box is the proved bound for all `w`). -/
def cmpCost (w : ℕ) : ℕ := if w = 1 then 2 else if w = 2 then 9 else 7 * w - 4

/-- Network model: Batcher comparators times comparator cost, `n = 2^p`. -/
def networkUB (p w : ℕ) : ℕ := oemSort p * cmpCost w

/-- Plain `2^w`-bucket counting model, `n = 2^p`: decode + emit `2 n (2^(w+1) - 2w - 2)`,
count `(2^w - 1) T(n)` with the MODEL `T(n) = 7 n`. -/
def bucketUB (p w : ℕ) : ℕ :=
  2 * 2 ^ p * (2 ^ (w + 1) - 2 * w - 2) + (2 ^ w - 1) * (7 * 2 ^ p)

/-- Checker count of `exists_checker_B2`: `(n-1)(4w-3) + (n-2)`. -/
def checkerUB (n w : ℕ) : ℕ := (n - 1) * (4 * w - 3) + (n - 2)

theorem checkerUB_eq (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) :
    checkerUB n w + 2 * n + 4 * w = 4 * n * w + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hw
  have h1 : 2 + m - 1 = m + 1 := by omega
  have h2 : 4 * (1 + v) - 3 = 4 * v + 1 := by omega
  have h3 : 2 + m - 2 = m := by omega
  unfold checkerUB
  rw [h1, h2, h3]
  ring

theorem oemSort_ge (p : ℕ) : 2 ^ p ≤ oemSort p + 1 := by
  induction p with
  | zero => simp [oemSort]
  | succ p ih =>
    simp only [oemSort, oemMerge_closed]
    have : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
    rw [this]
    nlinarith [Nat.zero_le (p * 2 ^ p)]

theorem cmpCost_ge (w : ℕ) (hw : 1 ≤ w) : 4 * w - 2 ≤ cmpCost w := by
  unfold cmpCost
  split_ifs <;> omega

/-- The checker formula is below the Batcher-network formula for every `n = 2^p ≥ 2`, `w ≥ 1`. -/
theorem checkerUB_le_networkUB (p w : ℕ) (hp : 1 ≤ p) (hw : 1 ≤ w) :
    checkerUB (2 ^ p) w ≤ networkUB p w := by
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hS := oemSort_ge p
  have hc := cmpCost_ge w hw
  unfold checkerUB networkUB
  have e : (2 ^ p - 1) * (4 * w - 3) + (2 ^ p - 2) ≤ (2 ^ p - 1) * (4 * w - 2) := by
    have : (2 ^ p - 1) * (4 * w - 2) = (2 ^ p - 1) * (4 * w - 3) + (2 ^ p - 1) := by
      have : 4 * w - 2 = (4 * w - 3) + 1 := by omega
      rw [this]; ring
    omega
  calc _ ≤ (2 ^ p - 1) * (4 * w - 2) := e
    _ ≤ oemSort p * (4 * w - 2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ oemSort p * cmpCost w := Nat.mul_le_mul_left _ hc

/-- Numeric crossover facts for the plain-bucket model against Batcher (`n = 2^p`):
bucket wins up to `w*-1`, network wins from `w*`. -/
theorem crossover_p4 : bucketUB 4 3 < networkUB 4 3 ∧ networkUB 4 4 ≤ bucketUB 4 4 := by
  decide

theorem crossover_p10 : bucketUB 10 6 < networkUB 10 6 ∧ networkUB 10 7 ≤ bucketUB 10 7 := by
  decide

theorem crossover_p20 : bucketUB 20 9 < networkUB 20 9 ∧ networkUB 20 10 ≤ bucketUB 20 10 := by
  decide

/-! ## Open lower-bound Props -/

/-- **OPEN.** (A) "counting is optimal up to `c` for short keys": for `n ≥ 2`, `w ≥ 1` with
`w ≤ (αn/αd) log₂ n`, every `B₂` sorter has `κ n w² ≤ c · size`.  The shape `n w²` is the
Koucký–Král / Asharov–Lin–Shi upper bound (constant unknown, `κ` is the reciprocal of the
unknown constant; KK's counting needs `α ≤ 1/10`).  Missing: ANY lower bound `ω(n w)` for
key-only sorting with `w ≤ log n`; the known conditional bounds need payload
(`data/external/sort_upper_ceiling.md`). -/
def CountingOptimalOpen (κ c αn αd : ℕ) : Prop :=
  ∀ n w : ℕ, 2 ≤ n → 1 ≤ w → αd * w ≤ αn * Nat.log2 n →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
      κ * n * w * w ≤ c * C.size

/-- **OPEN.** (B) "networks are optimal up to `c` for long keys": for `n ≥ 2` and
`w ≥ (βn/βd) log₂ n`, every `B₂` sorter has `n w log₂ n ≤ c · size`.  Missing: any
`ω(n w)` lower bound for `w ≥ log n`; for `β = 1` it is `LongKeySortBound 1 c n0`. -/
def NetworkOptimalOpen (c βn βd : ℕ) : Prop :=
  ∀ n w : ℕ, 2 ≤ n → βn * Nat.log2 n ≤ βd * w →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
      n * w * Nat.log2 n ≤ c * C.size

/-- **OPEN.** Unified statement covering both regimes: `size ≥ n w min(w, log₂ n) / c`. -/
def SortUnifiedOpen (c : ℕ) : Prop :=
  ∀ n w : ℕ, 2 ≤ n → 1 ≤ w →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
      n * w * min w (Nat.log2 n) ≤ c * C.size

/-- The unified statement gives (A) for `α ≤ 1` with `κ = 1`. -/
theorem countingOptimal_of_unified {c αn αd : ℕ} (h : SortUnifiedOpen c) (hd : 0 < αd)
    (hα : αn ≤ αd) : CountingOptimalOpen 1 c αn αd := by
  intro n w hn hw hreg C hC
  have hwl : w ≤ Nat.log2 n := by
    have : αd * w ≤ αd * Nat.log2 n :=
      hreg.trans (Nat.mul_le_mul_right _ hα)
    exact Nat.le_of_mul_le_mul_left this hd
  have := h n w hn hw C hC
  rw [min_eq_left hwl] at this
  calc 1 * n * w * w = n * w * w := by ring
    _ ≤ c * C.size := this

/-- The unified statement gives (B) for `β ≥ 1`. -/
theorem networkOptimal_of_unified {c βn βd : ℕ} (h : SortUnifiedOpen c) (hd : 0 < βd)
    (hβ : βd ≤ βn) : NetworkOptimalOpen c βn βd := by
  intro n w hn hreg C hC
  have hlw : Nat.log2 n ≤ w := by
    have : βd * Nat.log2 n ≤ βd * w :=
      (Nat.mul_le_mul_right _ hβ).trans hreg
    exact Nat.le_of_mul_le_mul_left this hd
  have hw : 1 ≤ w := by
    have : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using hn)
    omega
  have := h n w hn hw C hC
  rw [min_eq_right hlw] at this
  exact this

/-- `NetworkOptimalOpen c 1 1` is the repo's `LongKeySortBound 1 c n0` (for `n0 ≥ 2`). -/
theorem longKeySortBound_of_networkOptimal {c n0 : ℕ} (h : NetworkOptimalOpen c 1 1)
    (hn0 : 2 ≤ n0) : LongKeySortBound 1 c n0 := by
  intro n w hn hw C hC
  have := h n w (le_trans hn0 hn) (by simpa using hw) C hC
  simpa using this

end SortVsCheck
