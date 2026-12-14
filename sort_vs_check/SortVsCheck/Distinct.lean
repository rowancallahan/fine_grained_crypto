module

public import SortVsCheck.Reduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Element distinctness from sorting, and a conditional sort/check separation

* `AllDistinct x`: the `n` keys of `x` are pairwise different. `ComputesDistinct D`: the single
  output of `D` is 1 exactly on such inputs.
* `distinct_of_sorter`: a sorter `C` yields a distinctness circuit with
  `(n - 1) * (4 * w - 3) + (n - 2)` additional gates (strict comparison of adjacent sorted keys,
  then an AND). Unconditional.
* `DistinctLowerBound c η`: an **external hypothesis, not proved here**. It is used only as a
  hypothesis of `sort_check_ratio_of_distinct` and `sort_check_ratio_unbounded`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-! ## Definitions -/

/-- The `n` keys of `x` are pairwise distinct. -/
def AllDistinct {n w : ℕ} (x : Fin (n * w) → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → key x i ≠ key x j

instance {n w : ℕ} (x : Fin (n * w) → Bool) : Decidable (AllDistinct x) := by
  unfold AllDistinct; infer_instance

/-- The single output of `C` is 1 exactly when the input keys are pairwise distinct. -/
def ComputesDistinct {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) 1) : Prop :=
  ∀ x, C.eval B2 x 0 = true ↔ AllDistinct x

/-! ### Sanity checks -/

-- n = 2, w = 1: keys (0,1) distinct, (1,1) not.
example : AllDistinct (n := 2) (w := 1) ![false, true] := by decide
example : ¬ AllDistinct (n := 2) (w := 1) ![true, true] := by decide
-- n = 3, w = 1: pigeonhole, never distinct.
example : ∀ x : Fin (3 * 1) → Bool, ¬ AllDistinct x := by decide
-- n = 3, w = 2: keys 00, 01, 11 distinct; 01, 11, 01 not.
example : AllDistinct (n := 3) (w := 2) ![false, false, false, true, true, true] := by decide
example : ¬ AllDistinct (n := 3) (w := 2) ![false, true, true, true, false, true] := by decide
-- n = 2, w = 2: exactly the 12 ordered pairs of distinct keys.
example : (Finset.univ.filter fun x : Fin (2 * 2) → Bool => AllDistinct x).card = 12 := by decide

/-! ## Combinatorics -/

theorem allDistinct_of_rearrangement {n w : ℕ} {x y : Fin (n * w) → Bool}
    (hr : Rearrangement x y) (h : AllDistinct x) : AllDistinct y := by
  obtain ⟨π, hπ⟩ := hr
  intro i j hij
  rw [hπ, hπ]
  exact h _ _ fun e => hij (π.injective e)

theorem allDistinct_of_rearrangement' {n w : ℕ} {x y : Fin (n * w) → Bool}
    (hr : Rearrangement x y) (h : AllDistinct y) : AllDistinct x := by
  obtain ⟨π, hπ⟩ := hr
  intro i j hij
  have h1 : key x i = key y (π.symm i) := by rw [hπ]; simp
  have h2 : key x j = key y (π.symm j) := by rw [hπ]; simp
  rw [h1, h2]
  exact h _ _ fun e => hij (π.symm.injective e)

/-- For sorted keys, distinctness is strict increase of adjacent keys. -/
theorem sorted_allDistinct_iff {n w : ℕ} {y : Fin (n * w) → Bool} (hs : SortedKeys y) :
    AllDistinct y ↔
      ∀ (i : ℕ) (h : i + 1 < n), val (key y ⟨i, by omega⟩) < val (key y ⟨i + 1, h⟩) := by
  constructor
  · intro hd i h
    have hle := hs ⟨i, by omega⟩ ⟨i + 1, h⟩ (by simp [Fin.le_def])
    have hne : key y ⟨i, by omega⟩ ≠ key y ⟨i + 1, h⟩ :=
      hd _ _ (fun e => by simpa using congrArg Fin.val e)
    refine lt_of_le_of_ne hle fun e => hne (val_injective e)
  · intro hadj
    have hlt : ∀ (i d : ℕ) (hi : i < n) (hd : i + d + 1 < n),
        val (key y ⟨i, hi⟩) < val (key y ⟨i + d + 1, hd⟩) := by
      intro i d hi hd
      induction d with
      | zero => exact hadj i hd
      | succ d ih => exact (ih (by omega)).trans (hadj (i + d + 1) hd)
    have key_ne : ∀ i j : Fin n, i < j → key y i ≠ key y j := by
      intro i j hij e
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij)
      have hl := hlt i d hi hj
      have he := congrArg val e
      exact absurd he (ne_of_lt hl)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key_ne i j h
    · exact (key_ne j i h).symm

/-- The strict adjacent comparison (true when out of range). -/
def adjLt {n w : ℕ} (i : ℕ) (x : Fin (n * w) → Bool) : Bool :=
  if h : i + 1 < n then decide (val (key x ⟨i, by omega⟩) < val (key x ⟨i + 1, h⟩)) else true

/-- The first `k` strict adjacent comparisons all hold. -/
def allLt {n w : ℕ} (k : ℕ) (x : Fin (n * w) → Bool) : Bool :=
  decide (∀ i < k, adjLt (n := n) (w := w) i x = true)

theorem allLt_iff {n w : ℕ} (x : Fin (n * w) → Bool) :
    allLt (n := n) (n - 1) x = true ↔
      ∀ (i : ℕ) (h : i + 1 < n), val (key x ⟨i, by omega⟩) < val (key x ⟨i + 1, h⟩) := by
  rw [allLt, decide_eq_true_iff]
  simp only [adjLt]
  constructor
  · intro h i hi
    have := h i (by omega)
    simpa [hi] using this
  · intro h i hi
    have hi' : i + 1 < n := by omega
    simpa [hi'] using h i hi'

/-! ## Synthesis -/

section Synth

open Cslib.Circuits

/-- Ripple comparison of two words read from available functions. -/
theorem cmpF_synth {N w : ℕ} (α β : Fin w → (Fin N → Bool) → Bool)
    {s : Set ((Fin N → Bool) → Bool)} (hα : ∀ j, α j ∈ s) (hβ : ∀ j, β j ∈ s)
    {c : (Fin N → Bool) → Bool} {k : ℕ} (hc : Synthesis B2 s {c} k) :
    Synthesis B2 s {fun x => cmp (fun j => α j x) (fun j => β j x) (c x)} (k + 4 * w) := by
  induction w generalizing c k with
  | zero => exact hc
  | succ w ih =>
    have hstep : Synthesis B2 s
        {fun x => SortVsCheck.mux (α (Fin.last w) x) (β (Fin.last w) x) (c x)} (k + 4) :=
      hc.trans (basisCosts_B2.mux _ _ _ _ (Or.inl (hα _)) (Or.inl (hβ _)) (Or.inr rfl))
    have := ih (fun j => α j.castSucc) (fun j => β j.castSucc) (fun j => hα _) (fun j => hβ _)
      hstep
    rw [show k + 4 * (w + 1) = k + 4 + 4 * w by ring]
    exact this

/-- Strict comparison `val a < val b` of two `w+1`-bit words from available functions,
with `1 + 4 * w` gates. -/
theorem lt_synth {N w : ℕ} (α β : Fin (w + 1) → (Fin N → Bool) → Bool)
    {s : Set ((Fin N → Bool) → Bool)} (hα : ∀ j, α j ∈ s) (hβ : ∀ j, β j ∈ s) :
    Synthesis B2 s {fun x => decide (val (fun j => α j x) < val (fun j => β j x))} (1 + 4 * w) := by
  have h1 : Synthesis B2 s {fun x => !α (Fin.last w) x && β (Fin.last w) x} 1 := by
    simpa using (Synthesis.of_mem (hα (Fin.last w))).combine (Synthesis.of_mem (hβ (Fin.last w)))
      (b2_gate (α (Fin.last w)) (β (Fin.last w)) fun a b => !a && b)
  have := cmpF_synth (fun j => α j.castSucc) (fun j => β j.castSucc) (fun j => hα _)
    (fun j => hβ _) h1
  convert this using 2
  funext x
  have e : cmp (fun j => α j x) (fun j => β j x) false =
      cmp (fun j : Fin w => α j.castSucc x) (fun j => β j.castSucc x)
        (!α (Fin.last w) x && β (Fin.last w) x) := by
    show cmp _ _ (SortVsCheck.mux (α (Fin.last w) x) (β (Fin.last w) x) false) = _
    congr 1
    cases α (Fin.last w) x <;> cases β (Fin.last w) x <;> rfl
  rw [← e, cmp_eq]
  simp

theorem adjLt_synth {N n w : ℕ} {s : Set ((Fin N → Bool) → Bool)}
    (Y : Fin (n * (w + 1)) → (Fin N → Bool) → Bool) (hY : ∀ p, Y p ∈ s) (i : ℕ) (h : i + 1 < n) :
    Synthesis B2 s {fun x => adjLt (n := n) (w := w + 1) i (fun p => Y p x)} (1 + 4 * w) := by
  have := lt_synth (N := N) (w := w) (fun j => Y (pos ⟨i, by omega⟩ j))
    (fun j => Y (pos ⟨i + 1, h⟩ j)) (fun j => hY _) (fun j => hY _)
  convert this using 2
  funext x
  simp only [adjLt, h, ↓reduceDIte]
  rfl

theorem allLt_synth {N n w : ℕ} {s : Set ((Fin N → Bool) → Bool)}
    (Y : Fin (n * (w + 1)) → (Fin N → Bool) → Bool) (hY : ∀ p, Y p ∈ s) (k : ℕ) (hk : k + 2 ≤ n) :
    Synthesis B2 s {fun x => allLt (n := n) (w := w + 1) (k + 1) (fun p => Y p x)}
      ((k + 1) * (1 + 4 * w) + k) := by
  induction k with
  | zero =>
    have := adjLt_synth (w := w) Y hY 0 (by omega : 0 + 1 < n)
    have e : (fun x => allLt (n := n) (w := w + 1) (0 + 1) (fun p => Y p x)) =
        fun x => adjLt (n := n) (w := w + 1) 0 (fun p => Y p x) := by
      funext x; simp [allLt]
    rw [e, show (0 + 1) * (1 + 4 * w) + 0 = 1 + 4 * w by ring]
    exact this
  | succ k ih =>
    have := (ih (by omega)).combine (adjLt_synth (w := w) Y hY (k + 1) (by omega))
      (b2_gate _ _ and)
    have e : (fun x => allLt (n := n) (w := w + 1) (k + 1 + 1) (fun p => Y p x)) =
        fun x => allLt (n := n) (w := w + 1) (k + 1) (fun p => Y p x) &&
          adjLt (n := n) (w := w + 1) (k + 1) (fun p => Y p x) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [allLt, decide_eq_true_iff, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h (k + 1) (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
        · exact h1 i h
        · exact h2
    rw [e, show (k + 1 + 1) * (1 + 4 * w) + (k + 1) =
      (k + 1) * (1 + 4 * w) + k + (1 + 4 * w) + 1 by ring]
    exact this

end Synth

/-! ## Sorting yields distinctness -/

/-- **A sorter yields an element-distinctness circuit** (`n ≥ 2` keys of `w ≥ 1` bits) with
`(n - 1) * (4 * w - 3) + (n - 2)` additional gates. Sort, then AND the `n - 1` strict
comparisons of adjacent output keys. -/
theorem distinct_of_sorter {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hC : Sorts B2 C) :
    ∃ D : Circuit (fullSignature 2 Bool) (n * w) 1, ComputesDistinct D ∧
      D.size ≤ C.size + ((n - 1) * (4 * w - 3) + (n - 2)) := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  let Y : Fin ((n + 2) * (w + 1)) → (Fin ((n + 2) * (w + 1)) → Bool) → Bool :=
    fun p x => C.eval B2 x p
  have hsyn := allLt_synth (n := n + 2) (w := w) (s := available B2 C.program) Y
    (fun p => mem_available.mpr ⟨C.outputs p, fun x => rfl⟩) n le_rfl
  obtain ⟨g₂, p₂, hg, -, hout⟩ := hsyn _ C.program subset_rfl
  obtain ⟨wire, hwire⟩ := mem_available.mp (hout rfl)
  refine ⟨⟨p₂, fun _ => wire⟩, fun x => ?_, ?_⟩
  · change p₂.trace B2 x wire = true ↔ _
    rw [hwire x]
    show allLt (n := n + 2) (n + 2 - 1) (C.eval B2 x) = true ↔ _
    rw [allLt_iff]
    rw [← sorted_allDistinct_iff (hC x).2]
    exact ⟨allDistinct_of_rearrangement' (hC x).1, allDistinct_of_rearrangement (hC x).1⟩
  · change g₂ ≤ _
    have : C.size = _ := rfl
    have e : n + 2 - 1 = n + 1 := rfl
    have e1 : 4 * (w + 1) - 3 = 1 + 4 * w := by omega
    have e2 : n + 2 - 2 = n := rfl
    rw [e, e1, e2]
    nlinarith

end SortVsCheck
