module

public import SortVsCheck.JobCosts

/-!
# Two comparisons on a shared key: how much can they overlap?

`ComputesTwoCmp w C`: `C` has the two outputs `[a ≤ b]` and `[b ≤ c]` on three `w`-bit keys.

* Proved (`twoCmp_size_ge`): `3w - 2 ≤ size`, i.e. `2 CMP(w) - w` against the proved single
  comparison bound `CMP(w) = 2w - 1` (`job2_lower`). The constant is `c = w`: it grows.
* `TwoCmpNoShareOpen c`: `2 (2w - 1) - c ≤ size`. **PROVED for `c = 0`** in `BranchBound.lean`
  (`twoCmpNoShare_zero`, Astra's first-branching argument, formalised by induction on the last gate). The stronger `TwoCmpNoShareStrongOpen c` measures against the conjectured
  `CMP(w) = 4w - 3`. Exact SAT data (`data/core/OVERLAP.md` §4): sizes 2 (w=1) and 10 (w=2), so
  `c = 0` for both versions at `w ≤ 2`.

See `data/core/STATUS_noshare.md` for why the natural fan-out count does not close the gap.
-/

@[expose] public section

namespace SortVsCheck
namespace JobCosts
open Cslib.Circuits

/-- `C` outputs `[a ≤ b]` (output 0) and `[b ≤ c]` (output 1). -/
def ComputesTwoCmp (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) 2) : Prop :=
  ∀ x, C.eval B2 x 0 = LE3 w 0 1 x ∧ C.eval B2 x 1 = LE3 w 1 2 x

/-- Every input bit is essential for the pair `([a ≤ b], [b ≤ c])`. -/
theorem twoCmp_essential {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 2}
    (hC : ComputesTwoCmp w C) (p : Fin (3 * w)) : EssentialAt (C.eval B2) p := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have key_lemma : ∀ (P Q : Fin 3 → Bool) (a b : Fin 3) (o : Fin 2),
      (∀ t, t ≠ i → P t = Q t) →
      (∀ x, C.eval B2 x o = LE3 w a b x) →
      LE3 w a b (unitKeys P j) ≠ LE3 w a b (unitKeys Q j) →
      EssentialAt (C.eval B2) (pos i j) := by
    intro P Q a b o hPQ ho hne
    refine ⟨unitKeys P j, unitKeys Q j, ?_, fun he => ?_⟩
    · intro k hk
      obtain ⟨t, j', rfl⟩ := pos_surjective k
      simp only [unitKeys, ofKeys_pos]
      by_cases ht : t = i
      · subst ht
        have : j' ≠ j := fun e => hk (by rw [e])
        simp [this]
      · rw [hPQ t ht]
    · have := congrFun he o
      rw [ho, ho] at this
      exact hne this
  have hi3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi3 i with rfl | rfl | rfl
  · refine key_lemma (fun _ => false) (fun t => decide (t = 0)) 0 1 0
      (by intro t ht; simp [ht]) (fun x => (hC x).1) ?_
    rw [le3_unit_eq _ j 0 1 rfl, le3_unit_pos _ j 0 1 (by simp) (by simp)]
    decide
  · refine key_lemma (fun _ => false) (fun t => decide (t = 1)) 1 2 1
      (by intro t ht; simp [ht]) (fun x => (hC x).2) ?_
    rw [le3_unit_eq _ j 1 2 rfl, le3_unit_pos _ j 1 2 (by simp) (by simp)]
    decide
  · refine key_lemma (fun _ => true) (fun t => decide (t ≠ 2)) 1 2 1
      (by intro t ht; simp [ht]) (fun x => (hC x).2) ?_
    rw [le3_unit_eq _ j 1 2 rfl, le3_unit_pos _ j 1 2 (by simp) (by simp)]
    decide

/-- **Proved joint bound** `3w - 2` (all `3w` inputs essential, two outputs). Against the proved
single bound `2w - 1` this is `2 (2w - 1) - w`: the overlap allowance `c = w` grows with `w`. -/
theorem twoCmp_size_ge {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 2}
    (hC : ComputesTwoCmp w C) : 3 * w - 2 ≤ C.size := by
  have := size_ge_of_essential C (twoCmp_essential hC)
  omega

theorem twoCmp_size_ge' {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 2}
    (hC : ComputesTwoCmp w C) : 2 * (2 * w - 1) - w ≤ C.size := by
  have := twoCmp_size_ge hC
  omega

/-- No overlap beyond `c`, measured against the PROVED single bound `2w - 1`. Proved for `c = 0`:
`twoCmpNoShare_zero` (`BranchBound.lean`). -/
def TwoCmpNoShareOpen (c : ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (3 * w) 2), ComputesTwoCmp w C → 2 * (2 * w - 1) - c ≤ C.size

/-- **OPEN.** No overlap beyond a constant, measured against the CONJECTURED single bound
`4w - 3` (`TwoKeyCheckerTarget`). True with `c = 0` at `w = 1, 2` by SAT (OVERLAP.md §4). -/
def TwoCmpNoShareStrongOpen (c : ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (3 * w) 2), ComputesTwoCmp w C → 2 * (4 * w - 3) - c ≤ C.size

/-- The strong form implies the weak one. -/
theorem noShare_of_strong {c : ℕ} (h : TwoCmpNoShareStrongOpen c) : TwoCmpNoShareOpen c :=
  fun w C hC => le_trans (by omega) (h w C hC)

end JobCosts
end SortVsCheck
