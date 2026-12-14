module

public import SortVsCheck.Trivial
public import SortVsCheck.Checker

/-!
# Reduction: a sorter yields a checker

`x` is sorted iff `S x = x`. So from a sorter `S` we get a checker by comparing each output bit
with the corresponding input bit (`n * w` XNOR gates) and ANDing the results (`n * w - 1` gates).
Basis: all 2-input gates (`B2`), size = gate count.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- A sorter fixes exactly the sorted inputs. -/
theorem Sorts.eval_eq_self_iff {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ}
    {S : Circuit σ (n * w) (n * w)} (hS : Sorts I S) (x : Fin (n * w) → Bool) :
    S.eval I x = x ↔ SortedKeys x := by
  constructor
  · intro h
    have := (hS x).2
    rwa [h] at this
  · intro h
    exact sorted_rearrangement_unique (hS x).2 h (hS x).1 ⟨1, fun _ => rfl⟩

/-- The first `k` positions of `f x` agree with `x`. -/
def agree {N : ℕ} (f : Fin N → (Fin N → Bool) → Bool) (k : ℕ) (x : Fin N → Bool) : Bool :=
  decide (∀ p : Fin N, p.val < k → f p x = x p)

/-- Comparing `k + 1` available functions with the inputs: `k + 1` XNORs and `k` ANDs. -/
theorem agree_synth {N : ℕ} (f : Fin N → (Fin N → Bool) → Bool)
    {s : Set ((Fin N → Bool) → Bool)} (hin : inputs N ⊆ s) (hf : ∀ p, f p ∈ s)
    (k : ℕ) (hk : k + 1 ≤ N) : Synthesis B2 s {agree f (k + 1)} (2 * k + 1) := by
  have hx : ∀ p : Fin N, Synthesis B2 s {fun x => f p x == x p} 1 := fun p => by
    simpa using (Synthesis.of_mem (hf p)).combine (Synthesis.of_mem (hin ⟨p, rfl⟩))
      (b2_gate (f p) (fun x => x p) fun a b => a == b)
  induction k with
  | zero =>
    have e : agree f (0 + 1) = fun x => f ⟨0, by omega⟩ x == x ⟨0, by omega⟩ := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [agree, decide_eq_true_iff, beq_iff_eq]
      constructor
      · intro h; exact h _ (by simp)
      · intro h p hp
        have : p = ⟨0, by omega⟩ := Fin.ext (by simpa using hp)
        rw [this]; exact h
    rw [e]
    exact hx _
  | succ k ih =>
    have := (ih (by omega)).combine (hx ⟨k + 1, by omega⟩) (b2_gate _ _ and)
    have e : agree f (k + 1 + 1) =
        fun x => agree f (k + 1) x && (f ⟨k + 1, by omega⟩ x == x ⟨k + 1, by omega⟩) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [agree, decide_eq_true_iff, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h; exact ⟨fun p hp => h p (by omega), h _ (by simp)⟩
      · rintro ⟨h1, h2⟩ p hp
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with h | h
        · exact h1 p h
        · have : p = ⟨k + 1, by omega⟩ := Fin.ext h
          rw [this]; exact h2
    rw [e, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
    exact this

/-- **A sorter yields a checker** with at most `2 * (n * w) - 1` more gates. -/
theorem checker_of_sorter {n w : ℕ} (hnw : 1 ≤ n * w)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hS : Sorts B2 S) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1,
      ChecksSorted B2 K ∧ K.size ≤ S.size + 2 * (n * w) - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n * w = k + 1 := ⟨n * w - 1, by omega⟩
  let f : Fin (n * w) → (Fin (n * w) → Bool) → Bool := fun p x => S.eval B2 x p
  have hsyn := agree_synth f (s := available B2 S.program) (inputs_subset_available _)
    (fun p => mem_available.mpr ⟨S.outputs p, fun x => rfl⟩) k (by omega)
  obtain ⟨g₂, p₂, hg, -, hout⟩ := hsyn _ S.program subset_rfl
  obtain ⟨wire, hwire⟩ := mem_available.mp (hout rfl)
  refine ⟨⟨p₂, fun _ => wire⟩, fun x => ?_, ?_⟩
  · change p₂.trace B2 x wire = true ↔ _
    rw [hwire x, ← hS.eval_eq_self_iff x]
    simp only [agree, decide_eq_true_iff]
    constructor
    · intro h; funext p; exact h p (by omega)
    · intro h p _; exact congrFun h p
  · change g₂ ≤ _
    have : S.size = _ := rfl
    omega

/-- **Contrapositive form**: a lower bound `L` for checkers gives the lower bound
`L - (2 * (n * w) - 1)` for sorters. -/
theorem sorter_size_ge_of_checker_bound {n w L : ℕ} (hnw : 1 ≤ n * w)
    (hL : ∀ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K → L ≤ K.size)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hS : Sorts B2 S) :
    L ≤ S.size + 2 * (n * w) - 1 := by
  obtain ⟨K, hK, hs⟩ := checker_of_sorter hnw S hS
  exact (hL K hK).trans hs

end SortVsCheck
