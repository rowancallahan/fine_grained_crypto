module
public import SortVsCheck.KeyStepLog
public import SortVsCheck.Lift
public import SortVsCheck.TwoKeyWidth
/-!
# The isolation step, conditional

`IsolationStep a b K w0` (OPEN): fixing one key's top bit to `0` and all other tops to `1`
leaves an `(n-1)`-key `(w-1)`-bit sorter; the step says the removed key and bit cost at least
`a * w + b * n - K` classes, i.e. a family bound `B` at `(n, w)` gives `B + (a * w' + b * n' - K)`
at `(n + 1, w + 1) = (n', w')`.

Everything below is proved and only accumulates the step along the diagonal
`(2, v) → (2 + k, v + k)`:

* `sortFamBound_diag`: sum form;
* `strictSeparation_of_isolation_sum`: separation from the sum form;
* `strictSeparation_of_isolation_four`: `(a, b, K) = (4, 4, 10)` and the proved two-key
  bound `4 v - 1` give `StrictSeparation n w` for `n ≥ 3`, `w ≥ n - 2 + max w0 2`;
* `strictSeparation_of_isolation_slope`: `a ≥ 4`, any `b`, `K`, from a two-key bound `5 v - 3`,
  for `v ≥ 2 k² + K k + 1` (`n = 2 + k`, `w = v + k`);
* `strictSeparation_of_isolation_five`: `a ≥ 5`, any `b`, `K`, from the proved `4 v - 1`,
  for `v ≥ 2 k + K`.
-/
@[expose] public section
namespace SortVsCheck

/-- OPEN.  One more key and one more bit cost `a * (w+1) + b * (n+1) - K` more classes
(`n ≥ 2`, `w ≥ w0`). -/
def IsolationStep (a b K w0 : ℕ) : Prop :=
  ∀ n w B : ℕ, 2 ≤ n → w0 ≤ w → SortFamBound n w B →
    SortFamBound (n + 1) (w + 1) (B + (a * (w + 1) + b * (n + 1) - K))

/-- OPEN, semantic companion: every straight-line family of an `(n+1)`-key `(w+1)`-bit sorter
contains (after isolation) an `n`-key `w`-bit sorter family `T` with `N T` smaller by the step. -/
def IsolationSem (a b K w0 : ℕ) : Prop :=
  ∀ n w : ℕ, 2 ≤ n → w0 ≤ w → ∀ (S : Finset (BF ((n + 1) * (w + 1))))
    (F : (Fin ((n + 1) * (w + 1)) → Bool) → Fin ((n + 1) * (w + 1)) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∃ (F' : (Fin (n * w) → Bool) → Fin (n * w) → Bool) (T : Finset (BF (n * w))),
      IsSort F' ∧ SL T ∧ (∀ p, IsWire T (fun z => F' z p)) ∧
        N T + (a * (w + 1) + b * (n + 1) - K) ≤ N S

theorem isolationStep_of_sem {a b K w0 : ℕ} (h : IsolationSem a b K w0) :
    IsolationStep a b K w0 := by
  intro n w B hn hw hB S F hF hS hW
  obtain ⟨F', T, h1, h2, h3, h4⟩ := h n w hn hw S F hF hS hW
  have := hB T F' h1 h2 h3
  omega

/-- Diagonal accumulation from two keys of `v ≥ w0` bits. -/
theorem sortFamBound_diag {a b K w0 : ℕ} (h : IsolationStep a b K w0) {v B0 : ℕ}
    (hv : w0 ≤ v) (hB : SortFamBound 2 v B0) :
    ∀ k : ℕ, SortFamBound (2 + k) (v + k)
      (B0 + ∑ i ∈ Finset.range k, (a * (v + i + 1) + b * (3 + i) - K))
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (2 + k) (v + k) _ (by omega) (by omega) (sortFamBound_diag h hv hB k)
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    have e1 : v + k + 1 = v + (k + 1) := by omega
    have e2 : 2 + k + 1 = 3 + k := by omega
    rw [e2] at this
    simpa [e1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Separation from the sum form (`k ≥ 1`, `v ≥ 1`). -/
theorem strictSeparation_of_isolation_sum {a b K w0 : ℕ} (h : IsolationStep a b K w0)
    {v B0 : ℕ} (hv : w0 ≤ v) (hv1 : 1 ≤ v) (hB : SortFamBound 2 v B0) {k : ℕ} (hk : 1 ≤ k)
    (hm : (k + 1) * (4 * (v + k) - 3) + k <
      B0 + ∑ i ∈ Finset.range k, (a * (v + i + 1) + b * (3 + i) - K)) :
    StrictSeparation (2 + k) (v + k) := by
  refine strictSeparation_of_sortFamBound (by omega) (by omega) (sortFamBound_diag h hv hB k) ?_
  have e : 2 + k - 1 = k + 1 := by omega
  have e2 : 2 + k - 2 = k := by omega
  rw [e, e2]
  exact hm

/-- Lower bound for the sum when `a ≥ 4`. -/
theorem isolation_sum_lb {a b K : ℕ} (ha : 4 ≤ a) (v : ℕ) :
    ∀ k : ℕ, 4 * v * k + 2 * k * (k + 1) ≤
      ∑ i ∈ Finset.range k, (a * (v + i + 1) + b * (3 + i) - K) + k * K
  | 0 => by simp
  | k + 1 => by
    have ih := isolation_sum_lb (b := b) (K := K) ha v k
    rw [Finset.sum_range_succ]
    have h1 : 4 * (v + k + 1) ≤ a * (v + k + 1) := Nat.mul_le_mul_right _ ha
    have e1 : 4 * v * (k + 1) + 2 * (k + 1) * (k + 1 + 1)
        = (4 * v * k + 2 * k * (k + 1)) + 4 * (v + k + 1) := by ring
    have e2 : (k + 1) * K = k * K + K := by ring
    rw [e1, e2]
    omega

/-- `(4, 4, 10)` and the proved two-key bound `4 v - 1`: strict separation for all `n ≥ 3`,
`w ≥ n - 2 + max w0 2`. -/
theorem strictSeparation_of_isolation_four {w0 : ℕ} (h : IsolationStep 4 4 10 w0)
    {n w : ℕ} (hn : 3 ≤ n) (hw : n - 2 + max w0 2 ≤ w) : StrictSeparation n w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + k := ⟨w - k, by omega⟩
  have hv : max w0 2 ≤ v := by omega
  have hv2 : 2 ≤ v := le_trans (le_max_right _ _) hv
  have hw0 : w0 ≤ v := le_trans (le_max_left _ _) hv
  refine strictSeparation_of_isolation_sum h hw0 (by omega) (sortFamBound_two hv2) (k := k)
    (by omega) ?_
  have lb := isolation_sum_lb (a := 4) (b := 4) (K := 10) le_rfl v k
  have hs : ∑ i ∈ Finset.range k, (4 * (v + i + 1) + 4 * (3 + i) - 10)
      = ∑ i ∈ Finset.range k, (8 * i + 4 * v + 6) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    omega
  rw [hs]
  have hc : ∑ i ∈ Finset.range k, (8 * i + 4 * v + 6) = 4 * k * k + 2 * k + 4 * v * k := by
    clear lb hs hw hn h
    generalize k = k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hc]
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * (v + k) - 3 := ⟨_, rfl⟩
  rw [← hT]
  have hT3 : T + 3 = 4 * v + 4 * k := by omega
  have hT4 : (k + 1) * T + 3 * (k + 1) = (k + 1) * (4 * v + 4 * k) := by rw [← hT3]; ring
  have h41 : 4 * v - 1 + 1 = 4 * v := by omega
  nlinarith

/-- `a ≥ 4`, any `b`, `K`: from a two-key bound `5 v - 3`, separation for `v ≥ 2 k² + K k + 1`. -/
theorem strictSeparation_of_isolation_slope {a b K w0 : ℕ} (h : IsolationStep a b K w0)
    (ha : 4 ≤ a) {v : ℕ} (hv : w0 ≤ v) (hB : SortFamBound 2 v (5 * v - 3))
    {k : ℕ} (hk : 1 ≤ k) (hvk : 2 * k * k + K * k + 1 ≤ v) :
    StrictSeparation (2 + k) (v + k) := by
  refine strictSeparation_of_isolation_sum h hv (by nlinarith) hB hk ?_
  have lb := isolation_sum_lb (b := b) (K := K) ha v k
  have h5 : 5 * v - 3 + 3 = 5 * v := by
    have : 1 ≤ v := by nlinarith
    omega
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * (v + k) - 3 := ⟨_, rfl⟩
  rw [← hT]
  have hv1 : 1 ≤ v := by nlinarith
  have hT3 : T + 3 = 4 * v + 4 * k := by omega
  have hT4 : (k + 1) * T + 3 * (k + 1) = (k + 1) * (4 * v + 4 * k) := by rw [← hT3]; ring
  nlinarith

/-- `a ≥ 5`, any `b`, `K`: from the PROVED two-key bound `4 v - 1`, separation for
`v ≥ 2 k + K` (`v ≥ 2`). -/
theorem strictSeparation_of_isolation_five {a b K w0 : ℕ} (h : IsolationStep a b K w0)
    (ha : 5 ≤ a) {v : ℕ} (hv : w0 ≤ v) (hv2 : 2 ≤ v)
    {k : ℕ} (hk : 1 ≤ k) (hvk : 2 * k + K ≤ v) :
    StrictSeparation (2 + k) (v + k) := by
  refine strictSeparation_of_isolation_sum h hv (by omega) (sortFamBound_two hv2) hk ?_
  have lb := isolation_sum_lb (b := b) (K := K) (by omega : 4 ≤ a) v k
  have lb5 : ∀ m : ℕ, 5 * v * m + 2 * m * (m + 1) ≤
      ∑ i ∈ Finset.range m, (a * (v + i + 1) + b * (3 + i) - K) + m * K := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : 5 * (v + m + 1) ≤ a * (v + m + 1) := Nat.mul_le_mul_right _ ha
      have e1 : 5 * v * (m + 1) + 2 * (m + 1) * (m + 1 + 1)
          = (5 * v * m + 2 * m * (m + 1)) + 5 * v + 4 * (m + 1) := by ring
      have e2 : (m + 1) * K = m * K + K := by ring
      rw [e1, e2]
      omega
  have := lb5 k
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * (v + k) - 3 := ⟨_, rfl⟩
  rw [← hT]
  have hT3 : T + 3 = 4 * v + 4 * k := by omega
  have hT4 : (k + 1) * T + 3 * (k + 1) = (k + 1) * (4 * v + 4 * k) := by rw [← hT3]; ring
  have h41 : 4 * v - 1 + 1 = 4 * v := by omega
  nlinarith

end SortVsCheck
