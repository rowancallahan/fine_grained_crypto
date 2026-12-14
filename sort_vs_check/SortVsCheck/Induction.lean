module

public import SortVsCheck.Margins
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Induction skeleton for separation at every `n` and `w`

`KeyStep w` is an OPEN property, not an assumption of any main theorem: removing one key from a
sorter of `n + 1` keys saves at least `4w − 2` gates (the cost of adding one key to the checker).
`strictSeparation_of_keyStep` shows it is exactly what is missing: base case `n = 2` (proved,
`many_key_lower_bound`) plus `KeyStep w` gives `StrictSeparation n w` for all `n ≥ 2`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- Open inductive step: a sorter of `n + 1` keys is at least `4w − 2` gates bigger than some
sorter of `n` keys. -/
def KeyStep (w : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ S : Circuit (fullSignature 2 Bool) ((n + 1) * w) ((n + 1) * w), Sorts B2 S →
    ∃ S' : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S' ∧ S'.size + (4 * w - 2) ≤ S.size

theorem sorter_bound_of_keyStep {w : ℕ} (hw : 1 ≤ w) (h : KeyStep w) :
    ∀ n : ℕ, 2 ≤ n → ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
      (n - 1) * (4 * w - 2) ≤ S.size := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro S hS; simpa using many_key_lower_bound 2 w le_rfl hw S hS
  | succ n hn ih =>
    intro S hS
    obtain ⟨S', hS', hsz⟩ := h n hn S hS
    have := ih S' hS'
    have e : (n + 1 - 1) * (4 * w - 2) = (n - 1) * (4 * w - 2) + (4 * w - 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega

theorem strictSeparation_of_keyStep {w : ℕ} (hw : 1 ≤ w) (h : KeyStep w) (n : ℕ) (hn : 2 ≤ n) :
    StrictSeparation n w := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := n) (w := w) hn hw
  refine ⟨K, hK, fun S hS => ?_⟩
  have h1 := sorter_bound_of_keyStep hw h n hn S hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 hs
  have e1 : m * (4 * (v + 1) - 2) = m * (4 * (v + 1) - 3) + m := by
    have : 4 * (v + 1) - 2 = (4 * (v + 1) - 3) + 1 := by omega
    rw [this]; ring
  omega

end SortVsCheck
