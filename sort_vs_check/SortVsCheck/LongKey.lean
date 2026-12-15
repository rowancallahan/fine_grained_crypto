module

public import SortVsCheck.Checker
public import SortVsCheck.Nand.Transfer
public import SortVsCheck.Nand.Checker

/-!
# Long-key regime: a CONDITIONAL sorter/checker ratio growing like `log n`

For keys at least `log₂ n` bits long, the best known sorters are comparator networks, with
`Θ(n w log n)` gates at best (AKS network, astronomical constant) and `Θ(n w log² n)` for
Batcher; the checker has `≤ 4 n w` gates.  Counting-type sorters (bucket, Koucký–Král) win only
for `w < log₂ n + const` (see `data/external/long_key_regime.md`).

`LongKeySortBound κnum κden n0` states `sorter size ≥ (κnum/κden) · n · w · log₂ n` for all
`n ≥ n0`, `w ≥ log₂ n`.  It is **OPEN** (not proved, not refuted: no known circuit contradicts it
for `κnum/κden ≤ 2`, `n0 = 4`).  Every theorem taking it as a hypothesis is **CONDITIONAL**.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- **OPEN.** Long-key sorter lower bound in `B₂`: for `n ≥ n0` keys of `w ≥ ⌊log₂ n⌋` bits,
every sorter has at least `(κnum/κden) · n · w · ⌊log₂ n⌋` gates. -/
def LongKeySortBound (κnum κden n0 : ℕ) : Prop :=
  ∀ n w : ℕ, n0 ≤ n → Nat.log2 n ≤ w →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
      κnum * n * w * Nat.log2 n ≤ κden * C.size

/-- **CONDITIONAL** on `LongKeySortBound κnum κden n0`.  For `n ≥ max n0 2` keys of
`w ≥ ⌊log₂ n⌋` bits there is a `B₂` checker `K` with
`κnum · ⌊log₂ n⌋ · |K| ≤ 4 κden |S|` for every sorter `S`: ratio `≥ κ log₂ n / 4`. -/
theorem longKey_ratio {κnum κden n0 : ℕ} (h : LongKeySortBound κnum κden n0) {n w : ℕ}
    (hn0 : n0 ≤ n) (hn : 2 ≤ n) (hw : Nat.log2 n ≤ w) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        κnum * Nat.log2 n * K.size ≤ 4 * κden * S.size := by
  have hl : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using hn)
  obtain ⟨K, hK, hs⟩ := exists_checker_B2_linear (n := n) (w := w) (by omega) (by omega)
  refine ⟨K, hK, fun S hS => ?_⟩
  have h1 := h n w hn0 hw S hS
  calc κnum * Nat.log2 n * K.size ≤ κnum * Nat.log2 n * (4 * n * w) :=
        Nat.mul_le_mul_left _ hs
    _ = 4 * (κnum * n * w * Nat.log2 n) := by ring
    _ ≤ 4 * (κden * S.size) := Nat.mul_le_mul_left _ h1
    _ = 4 * κden * S.size := by ring

/-- **CONDITIONAL** on `LongKeySortBound κnum κden n0` with `0 < κnum`: the ratio is unbounded.
For every `M` there is `n1` such that for all `n ≥ n1`, `w ≥ ⌊log₂ n⌋` there is a checker `K`
with `M · |K| ≤ |S|` for every sorter `S`. -/
theorem longKey_ratio_unbounded {κnum κden n0 : ℕ} (h : LongKeySortBound κnum κden n0)
    (hκ : 0 < κnum) (hd : 0 < κden) (M : ℕ) :
    ∃ n1 : ℕ, ∀ n w : ℕ, n1 ≤ n → Nat.log2 n ≤ w →
      ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
        ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
          M * K.size ≤ S.size := by
  refine ⟨max (max n0 2) (2 ^ (4 * κden * M)), fun n w hn hw => ?_⟩
  have hn0 : n0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hp : 2 ^ (4 * κden * M) ≤ n := le_trans (le_max_right _ _) hn
  have hL : 4 * κden * M ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 hp
  obtain ⟨K, hK, hS⟩ := longKey_ratio h hn0 hn2 hw
  refine ⟨K, hK, fun S hS' => ?_⟩
  have h1 := hS S hS'
  have h2 : 4 * κden * (M * K.size) ≤ 4 * κden * S.size :=
    calc 4 * κden * (M * K.size) = (4 * κden * M) * K.size := by ring
      _ ≤ (κnum * Nat.log2 n) * K.size :=
        Nat.mul_le_mul_right _ (le_trans hL (Nat.le_mul_of_pos_left _ hκ))
      _ ≤ 4 * κden * S.size := h1
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

namespace Nand
open SortVsCheck.Nand

/-- **CONDITIONAL** on `LongKeySortBound κnum κden n0` (a `B₂` statement; it transfers to NAND
because a NAND sorter is a no-larger `B₂` sorter, `sorts_b2_of_nand`).  NAND instance: a NAND
checker `K` with `κnum · ⌊log₂ n⌋ · |K| ≤ 5 κden |S|` for every NAND sorter `S`
(`exists_checker_nand_linear`: `|K| ≤ 5 n w`). -/
theorem longKey_ratio_nand {κnum κden n0 : ℕ} (h : LongKeySortBound κnum κden n0) {n w : ℕ}
    (hn0 : n0 ≤ n) (hn : 2 ≤ n) (hw : Nat.log2 n ≤ w) :
    ∃ K : Circuit nandSig (n * w) 1, ChecksSorted nandI K ∧
      ∀ S : Circuit nandSig (n * w) (n * w), Sorts nandI S →
        κnum * Nat.log2 n * K.size ≤ 5 * κden * S.size := by
  have hl : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using hn)
  obtain ⟨K, hK, hs⟩ := exists_checker_nand_linear (n := n) (w := w) hn (by omega)
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨S', hS', hsz⟩ := sorts_b2_of_nand S hS
  have h1 := h n w hn0 hw S' hS'
  calc κnum * Nat.log2 n * K.size ≤ κnum * Nat.log2 n * (5 * n * w) :=
        Nat.mul_le_mul_left _ hs
    _ = 5 * (κnum * n * w * Nat.log2 n) := by ring
    _ ≤ 5 * (κden * S.size) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ hsz))
    _ = 5 * κden * S.size := by ring

end Nand

end SortVsCheck
