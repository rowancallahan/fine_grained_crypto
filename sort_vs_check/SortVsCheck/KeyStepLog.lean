module
public import SortVsCheck.KeyStep
/-!
# A logarithmic key step, conditional

`KeyStepLog a K w0 n0` (OPEN): one more key costs `a * w * log2 n - K` more classes.
Everything else is proved: accumulation (`sortFamBound_of_log`), an explicit ratio
`8 * S ≥ C * (a * (log2 n - 1) - 1)` (`sorter_ratio_of_log`), and unbounded ratio
(`sorter_ratio_ge_of_log`).
-/
@[expose] public section
namespace SortVsCheck
open Cslib.Circuits

/-- OPEN.  For `n ≥ n0`, `w ≥ w0`, one more key costs `a * w * log2 n - K` more classes. -/
def KeyStepLog (a K w0 n0 : ℕ) : Prop :=
  ∀ n w B : ℕ, n0 ≤ n → w0 ≤ w → SortFamBound n w B →
    SortFamBound (n + 1) w (B + (a * w * Nat.log2 n - K))

/-- Conditional accumulation. -/
theorem sortFamBound_of_log {a K w0 n0 : ℕ} (h : KeyStepLog a K w0 n0) {w B0 : ℕ}
    (hw : w0 ≤ w) (hB : SortFamBound n0 w B0) :
    ∀ n : ℕ, n0 ≤ n →
      SortFamBound n w (B0 + ∑ i ∈ Finset.Ico n0 n, (a * w * Nat.log2 i - K)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hB
  | succ n hn ih =>
    have := h n w _ hn hw ih
    rwa [Finset.sum_Ico_succ_top hn, ← Nat.add_assoc]

theorem log2_le_succ_of_le_two_mul {n i : ℕ} (hi : 1 ≤ i) (h : n ≤ 2 * i) :
    Nat.log2 n ≤ Nat.log2 i + 1 := by
  have hn1 : 1 ≤ n ∨ n = 0 := by omega
  rcases hn1 with hn1 | rfl
  swap
  · simp
  have h1 : Nat.log2 n ≤ Nat.log2 (2 * i) := by
    rw [Nat.le_log2 (by omega)]
    exact le_trans ((Nat.le_log2 (by omega)).1 le_rfl) h
  have h2 : Nat.log2 (2 * i) = Nat.log2 i + 1 := by
    have := Nat.log2_two_mul (n := i) (by omega)
    omega
  omega

/-- OPEN (semantic form).  For `n ≥ n0`, `w ≥ w0`, every SL family over `(n+1)*w` variables
containing the wires of a sorting function of `n+1` keys yields (by fixing a key to a constant,
pruning, transporting) an SL family over `n*w` variables containing the wires of a sorting
function of `n` keys, with `a * w - K` fewer classes. -/
def KeyStepSem (a K w0 n0 : ℕ) : Prop :=
  ∀ n w : ℕ, n0 ≤ n → w0 ≤ w →
    ∀ (S : Finset (BF ((n + 1) * w))) (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
      IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∃ (_k : Fin (n + 1)) (_c : Bool) (F' : (Fin (n * w) → Bool) → Fin (n * w) → Bool)
        (T : Finset (BF (n * w))),
        IsSort F' ∧ SL T ∧ (∀ p, IsWire T (fun z => F' z p)) ∧ N T + (a * w - K) ≤ N S

theorem keyStepLin_of_sem {a K w0 n0 : ℕ} (h : KeyStepSem a K w0 n0) : KeyStepLin a K w0 n0 := by
  intro n w B hn hw hB S F hF hS hW
  obtain ⟨_, _, F', T, h1, h2, h3, h4⟩ := h n w hn hw S F hF hS hW
  have := hB T F' h1 h2 h3
  omega

/-- **Explicit ratio.** `n0 ≥ 3`, `n ≥ 2 * n0`, `w ≥ max w0 K 1`: the checker `C` of
`exists_checker_B2` satisfies `C.size * (a * (log2 n - 1) - 1) ≤ 8 * S.size` for every sorter `S`. -/
theorem sorter_ratio_of_log {a K w0 n0 n w : ℕ} (h : KeyStepLog a K w0 n0) (hn0 : 3 ≤ n0)
    (hn : 2 * n0 ≤ n) (hw0 : w0 ≤ w) (hK : K ≤ w) (hw1 : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        C.size * (a * (Nat.log2 n - 1) - 1) ≤ 8 * S.size := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := n) (w := w) (by omega) hw1
  refine ⟨C, hC, fun S hS => ?_⟩
  have hb := sortFamBound_of_log h hw0 (sortFamBound_general (n := n0) hn0 w hw1) n (by omega)
  have hS' := size_of_sortFamBound hb S hS
  set t := a * w * (Nat.log2 n - 1) - K with ht
  have hsum : (n / 2) * t ≤ ∑ i ∈ Finset.Ico n0 n, (a * w * Nat.log2 i - K) := by
    calc (n / 2) * t = ∑ _i ∈ Finset.Ico ((n + 1) / 2) n, t := by
          simp [Finset.sum_const, Nat.card_Ico]
          left; omega
      _ ≤ ∑ i ∈ Finset.Ico ((n + 1) / 2) n, (a * w * Nat.log2 i - K) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_Ico] at hi
          have := log2_le_succ_of_le_two_mul (n := n) (i := i) (by omega) (by omega)
          have : a * w * (Nat.log2 n - 1) ≤ a * w * Nat.log2 i :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
  have hC4 : C.size ≤ 4 * w * (n - 1) := by
    refine hs.trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show 4 * (v + 1) - 3 = 4 * v + 1 by omega, show m + 1 - 2 = m - 1 by omega]
    have : m - 1 ≤ m := Nat.sub_le _ _
    nlinarith
  have ht2 : w * (a * (Nat.log2 n - 1) - 1) ≤ t := by
    rw [ht]
    have : a * w * (Nat.log2 n - 1) = w * (a * (Nat.log2 n - 1)) := by ring
    rw [this, Nat.mul_sub, Nat.mul_one]
    omega
  have h2 : n - 1 ≤ 2 * (n / 2) := by omega
  -- w * (C * x) ≤ 4w(n-1) * x ≤ 8 w S
  have key : w * (C.size * (a * (Nat.log2 n - 1) - 1)) ≤ w * (8 * S.size) := by
    set x := a * (Nat.log2 n - 1) - 1
    calc w * (C.size * x) ≤ w * (4 * w * (n - 1) * x) := by
          apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_right _ hC4
      _ = 4 * w * ((n - 1) * (w * x)) := by ring
      _ ≤ 4 * w * ((n - 1) * t) := by
          apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ ht2
      _ ≤ 4 * w * (2 * ((n / 2) * t)) := by
          apply Nat.mul_le_mul_left
          calc (n - 1) * t ≤ (2 * (n / 2)) * t := Nat.mul_le_mul_right _ h2
            _ = 2 * ((n / 2) * t) := by ring
      _ ≤ 4 * w * (2 * S.size) := by
          apply Nat.mul_le_mul_left; omega
      _ = w * (8 * S.size) := by ring
  exact Nat.le_of_mul_le_mul_left key hw1

/-- **Unbounded ratio.** With `a ≥ 1`, for every `r`, `n ≥ max (2 n0) (2^(8r+2))`: sorter ≥ `r` ×
checker (checker from `exists_checker_B2`). -/
theorem sorter_ratio_ge_of_log {a K w0 n0 : ℕ} (h : KeyStepLog a K w0 n0) (ha : 1 ≤ a)
    (hn0 : 3 ≤ n0) (r : ℕ) {n w : ℕ} (hn : max (2 * n0) (2 ^ (8 * r + 2)) ≤ n)
    (hw0 : w0 ≤ w) (hK : K ≤ w) (hw1 : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        r * C.size ≤ S.size := by
  obtain ⟨C, hC, hr⟩ := sorter_ratio_of_log h hn0 (le_trans (le_max_left _ _) hn) hw0 hK hw1
  refine ⟨C, hC, fun S hS => ?_⟩
  have hl : 8 * r + 2 ≤ Nat.log2 n := by
    have h2 : 2 ^ (8 * r + 2) ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_log2 (by omega)).2 h2
  have hx : 8 * r ≤ a * (Nat.log2 n - 1) - 1 := by
    have : Nat.log2 n - 1 ≤ a * (Nat.log2 n - 1) := Nat.le_mul_of_pos_left _ ha
    omega
  have := hr S hS
  have : C.size * (8 * r) ≤ 8 * S.size := le_trans (Nat.mul_le_mul_left _ hx) this
  nlinarith

/-! ### Amortised key step -/

/-- OPEN.  Amortised form: from a base bound at `n0`, `n ≥ n0` keys cost `a*(n-n0)*w` more
classes, less `K` per extra key and a one-off `K'`. -/
def KeyStepAmortised (a K K' w0 n0 : ℕ) : Prop :=
  ∀ n w B : ℕ, n0 ≤ n → w0 ≤ w → SortFamBound n0 w B →
    SortFamBound n w (B + a * (n - n0) * w - K * (n - n0) - K')

theorem keyStepAmortised_of_lin {a K w0 n0 : ℕ} (h : KeyStepLin a K w0 n0) :
    KeyStepAmortised a K 0 w0 n0 := by
  intro n w B hn hw hB S F hF hS hW
  obtain ⟨k, rfl⟩ : ∃ k, n = n0 + k := ⟨n - n0, by omega⟩
  have h1 := sortFamBound_of_lin h hw hB k S F hF hS hW
  rw [show n0 + k - n0 = k by omega]
  have : (a * w - K) * k = a * w * k - K * k := Nat.sub_mul _ _ _
  have e : a * k * w = a * w * k := by ring
  rw [e]
  rw [Nat.mul_comm k] at h1
  omega

/-- **Ratio from the amortised step** (`a = 5`, base three keys, `B = 6w`): for `n ≥ 13` and
`w ≥ max w0 (4K) K' 1`, every sorter has at least `17/16` of the checker. -/
theorem sorter_ratio_of_amortised {K K' w0 n w : ℕ} (h : KeyStepAmortised 5 K K' w0 3)
    (hn : 13 ≤ n) (hw0 : w0 ≤ w) (hK : 4 * K ≤ w) (hK' : K' ≤ w) (hw1 : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        17 * C.size ≤ 16 * S.size := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := n) (w := w) (by omega) hw1
  refine ⟨C, hC, fun S hS => ?_⟩
  have hb := size_of_sortFamBound
    (h n w _ (by omega) hw0 (sortFamBound_general (n := 3) (by omega) w hw1)) S hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [show m + 3 - 3 = m by omega, show 2 * 3 * (v + 1) + 3 - 3 = 6 * (v + 1) by omega] at hb
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show 4 * (v + 1) - 3 = 4 * v + 1 by omega] at hs
  have hS2 : 6 * (v + 1) + 5 * m * (v + 1) ≤ S.size + K * m + K' := by omega
  have p1 : 4 * K * m ≤ (v + 1) * m := Nat.mul_le_mul_right _ hK
  have p2 : 10 * (v + 1) ≤ m * (v + 1) := by
    have := Nat.mul_le_mul_right (v + 1) (show 10 ≤ m by omega)
    linarith
  nlinarith

end SortVsCheck
