module

public import SortVsCheck.Margins
public import SortVsCheck.Checker
public import Mathlib.Data.Nat.Log

/-!
# PLACE: sorting with rank advice

`PLACE(n, w)` with `b`-bit rank advice is the promise problem whose input is the `n * w` key bits
followed by `n * b` advice bits (the layout of `Defs.lean` is used for both blocks: bit `j` of
block `i` is at `i * b + j`, most significant first).  Block `i` of the advice is a rank
`π i = val (advice block i)`.

The promise (`PlacePromise`): the ranks are pairwise distinct, each `< n`, and they sort the keys
(`rank i < rank j → key i ≤ key j`, so equal keys may be ranked in either order).
Under the promise a circuit must output the sorted keys, with the same output convention as
`Sorts` (a rearrangement of the input keys in non-decreasing order).  Off the promise nothing is
required.  The advice width `b` is a parameter; the intended value is `Nat.clog 2 n`
(so that `2 ^ b ≥ n`).

* `sort_ge_place` (unconditional): a `B₂` sorter yields a PLACE circuit of the same size, by
  ignoring the advice inputs.
* `PlaceLogOpen cnum cden n0` (**OPEN**): every PLACE circuit has `≥ (cnum / cden) · n w log₂ n`
  gates.  Theorems whose names end `_of_open` are **conditional** on it.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- The key block of a PLACE input. -/
def placeKeys {n w b : ℕ} (z : Fin (n * w + n * b) → Bool) : Fin (n * w) → Bool :=
  fun i => z (Fin.castAdd (n * b) i)

/-- The advice block of a PLACE input. -/
def placeAdvice {n w b : ℕ} (z : Fin (n * w + n * b) → Bool) : Fin (n * b) → Bool :=
  fun i => z (Fin.natAdd (n * w) i)

/-- The rank carried by advice block `i`. -/
def placeRank {n w b : ℕ} (z : Fin (n * w + n * b) → Bool) (i : Fin n) : ℕ :=
  val (key (placeAdvice z) i)

/-- The promise: ranks are distinct, below `n`, and sort the keys. -/
def PlacePromise {n w b : ℕ} (z : Fin (n * w + n * b) → Bool) : Prop :=
  (∀ i, placeRank z i < n) ∧ (∀ i j, placeRank z i = placeRank z j → i = j) ∧
    ∀ i j, placeRank z i < placeRank z j → val (key (placeKeys z) i) ≤ val (key (placeKeys z) j)

/-- **PLACE.** On every input satisfying the promise, the circuit outputs the sorted keys. -/
def IsPlace {n w : ℕ} (b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w + n * b) (n * w)) : Prop :=
  ∀ z, PlacePromise z →
    Rearrangement (placeKeys z) (C.eval B2 z) ∧ SortedKeys (C.eval B2 z)

/-- Ignoring the advice: a sorter, read as a circuit on the longer input. -/
def sorterToPlace {n w : ℕ} (b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) :
    Circuit (fullSignature 2 Bool) (n * w + n * b) (n * w) :=
  C.mapInputs (Fin.castAdd (n * b))

theorem sorterToPlace_size {n w : ℕ} (b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) :
    (sorterToPlace b C).size = C.size := rfl

/-- **Sorting is at least as hard as PLACE** (unconditional). -/
theorem sort_ge_place {n w : ℕ} (b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w) (n * w))
    (hC : Sorts B2 C) : IsPlace b (sorterToPlace b C) ∧ (sorterToPlace b C).size = C.size := by
  refine ⟨fun z _ => ?_, rfl⟩
  have h : (sorterToPlace b C).eval B2 z = C.eval B2 (placeKeys z) := by
    unfold sorterToPlace
    rw [Circuit.eval_mapInputs]; rfl
  rw [h]; exact hC _

/-- A lower bound `L` for all PLACE circuits is a lower bound for all `B₂` sorters. -/
theorem sorter_lower_of_place_lower {n w : ℕ} (b L : ℕ)
    (h : ∀ C' : Circuit (fullSignature 2 Bool) (n * w + n * b) (n * w), IsPlace b C' → L ≤ C'.size) :
    ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C → L ≤ C.size := by
  intro C hC
  obtain ⟨h1, h2⟩ := sort_ge_place b C hC
  exact h2 ▸ h _ h1

/-- **OPEN.**  For `n ≥ n0` and `w ≥ ⌈log₂ n⌉`, every PLACE circuit (advice width `⌈log₂ n⌉`) has
`cden * size ≥ cnum * n * w * ⌊log₂ n⌋`. -/
def PlaceLogOpen (cnum cden n0 : ℕ) : Prop :=
  ∀ n w : ℕ, n0 ≤ n → Nat.clog 2 n ≤ w →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w + n * Nat.clog 2 n) (n * w),
      IsPlace (Nat.clog 2 n) C → cnum * n * w * Nat.log 2 n ≤ cden * C.size

/-- **Conditional** on `PlaceLogOpen`: every `B₂` sorter has `cden * size ≥ cnum n w ⌊log₂ n⌋`. -/
theorem sorter_lower_of_open {cnum cden n0 : ℕ} (hO : PlaceLogOpen cnum cden n0) {n w : ℕ}
    (hn : n0 ≤ n) (hw : Nat.clog 2 n ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hC : Sorts B2 C) :
    cnum * n * w * Nat.log 2 n ≤ cden * C.size := by
  obtain ⟨h1, h2⟩ := sort_ge_place (Nat.clog 2 n) C hC
  exact h2 ▸ hO n w hn hw _ h1

/-- **Conditional** on `PlaceLogOpen`: strict separation as soon as `4 * cden < cnum * ⌊log₂ n⌋`
(the checker has at most `4 n w` gates). -/
theorem strictSeparation_of_place_open {cnum cden n0 : ℕ} (hO : PlaceLogOpen cnum cden n0)
    {n w : ℕ} (hn0 : n0 ≤ n) (hn : 1 ≤ n) (hw : Nat.clog 2 n ≤ w) (hw1 : 1 ≤ w)
    (hlog : 4 * cden < cnum * Nat.log 2 n) : StrictSeparation n w := by
  obtain ⟨K, hK, hKs⟩ := exists_checker_B2_linear hn hw1
  refine ⟨K, hK, fun S hS => ?_⟩
  have h := sorter_lower_of_open hO hn0 hw S hS
  have hp : 0 < n * w := Nat.mul_pos hn hw1
  have h1 : cden * K.size ≤ cden * (4 * n * w) := Nat.mul_le_mul_left _ hKs
  have h2 : cden * (4 * n * w) < cnum * Nat.log 2 n * (n * w) := by
    calc cden * (4 * n * w) = (4 * cden) * (n * w) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hlog hp
  have h3 : cnum * Nat.log 2 n * (n * w) = cnum * n * w * Nat.log 2 n := by ring
  have : cden * K.size < cden * S.size := by omega
  exact lt_of_mul_lt_mul_left this (Nat.zero_le _)

/-- **Conditional** on `PlaceLogOpen` (explicit threshold): with `0 < cnum`, strict separation
for every `n ≥ max n0 (2 ^ (4 * cden / cnum + 1))` and `w ≥ ⌈log₂ n⌉`, `w ≥ 1`. -/
theorem strictSeparation_of_place_open_threshold {cnum cden n0 : ℕ} (hc : 0 < cnum)
    (hO : PlaceLogOpen cnum cden n0) {n w : ℕ} (hn0 : n0 ≤ n)
    (hn : 2 ^ (4 * cden / cnum + 1) ≤ n) (hw : Nat.clog 2 n ≤ w) (hw1 : 1 ≤ w) :
    StrictSeparation n w := by
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hl : 4 * cden / cnum + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  refine strictSeparation_of_place_open hO hn0 hn1 hw hw1 ?_
  have h1 : 4 * cden < (4 * cden / cnum + 1) * cnum := by
    have := Nat.lt_div_mul_add (a := 4 * cden) hc
    nlinarith [Nat.div_add_mod (4 * cden) cnum, Nat.mod_lt (4 * cden) hc]
  calc 4 * cden < (4 * cden / cnum + 1) * cnum := h1
    _ ≤ Nat.log 2 n * cnum := Nat.mul_le_mul_right _ hl
    _ = cnum * Nat.log 2 n := Nat.mul_comm _ _

end SortVsCheck
