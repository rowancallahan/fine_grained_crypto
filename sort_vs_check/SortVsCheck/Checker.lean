module

public import SortVsCheck.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Statement 3: a linear-size sortedness checker

Ripple comparison of each adjacent pair of keys, least significant bit first, then an AND of the
`n - 1` results. The construction is generic in the basis: it needs a one-gate-cost constant,
`!a || b` at cost `L`, the carry step `mux a b c = if a = b then c else b` at cost `M`, and AND at
cost `A`. In `B₂`: `L = 1`, `M = 4`, `A = 1`. In the De Morgan basis: `L = 2`, `M = 5`, `A = 1`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-- Carry step of the comparison: keep the carry if the bits agree, else take `b`. -/
def mux (a b c : Bool) : Bool := if a = b then c else b

/-- Ripple comparison with carry-in `c`, consuming bits from the least significant end. -/
def cmp : {w : ℕ} → (Fin w → Bool) → (Fin w → Bool) → Bool → Bool
  | 0, _, _, c => c
  | w + 1, a, b, c =>
    cmp (fun j => a j.castSucc) (fun j => b j.castSucc) (mux (a (Fin.last w)) (b (Fin.last w)) c)

/-- `cmp a b true` decides `val a ≤ val b`; `cmp a b false` decides `val a < val b`. -/
theorem cmp_eq {w : ℕ} (a b : Fin w → Bool) (c : Bool) :
    cmp a b c = if c then decide (val a ≤ val b) else decide (val a < val b) := by
  induction w generalizing c with
  | zero => cases c <;> simp [cmp, val]
  | succ w ih =>
    have key : ∀ (al bl c : Bool) (A B : ℕ),
        (if mux al bl c then decide (A ≤ B) else decide (A < B)) =
          if c then decide (2 * A + al.toNat ≤ 2 * B + bl.toNat)
          else decide (2 * A + al.toNat < 2 * B + bl.toNat) := by
      intro al bl c A B
      cases al <;> cases bl <;> cases c <;> simp [mux, Bool.toNat] <;> omega
    simp only [cmp, val, ih]
    exact key _ _ _ _ _

/-- Sortedness is a condition on adjacent keys. -/
theorem sortedKeys_iff_adjacent {n w : ℕ} (x : Fin (n * w) → Bool) :
    SortedKeys x ↔
      ∀ (i : ℕ) (h : i + 1 < n), val (key x ⟨i, by omega⟩) ≤ val (key x ⟨i + 1, h⟩) := by
  constructor
  · intro hs i h
    exact hs _ _ (by simp [Fin.le_def])
  · intro hadj i j hij
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only [Fin.le_def] at hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans (hadj (i + d) (by omega))

section Generic

variable {σ : Signature} (I : Interpretation σ Bool) (L M A : ℕ)

/-- What the construction needs from a basis. -/
structure BasisCosts : Prop where
  const : ∀ {N : ℕ} (s : Set ((Fin N → Bool) → Bool)), Synthesis I s {fun _ => true} 1
  le1 : ∀ {N : ℕ} (s : Set ((Fin N → Bool) → Bool)) (f g : (Fin N → Bool) → Bool),
    f ∈ s → g ∈ s → Synthesis I s {fun x => !f x || g x} L
  mux : ∀ {N : ℕ} (s : Set ((Fin N → Bool) → Bool)) (f g h : (Fin N → Bool) → Bool),
    f ∈ s → g ∈ s → h ∈ s → Synthesis I s {fun x => mux (f x) (g x) (h x)} M
  and : ∀ {N : ℕ} (f g : (Fin N → Bool) → Bool),
    Synthesis I {f, g} {fun x => f x && g x} A

variable {I L M A} (hB : BasisCosts I L M A)
include hB

theorem cmp_synth {N w : ℕ} (α β : Fin w → Fin N) {s : Set ((Fin N → Bool) → Bool)}
    (hin : inputs N ⊆ s) {c : (Fin N → Bool) → Bool} {k : ℕ} (hc : Synthesis I s {c} k) :
    Synthesis I s {fun x => cmp (x ∘ α) (x ∘ β) (c x)} (k + M * w) := by
  induction w generalizing c k with
  | zero => exact hc
  | succ w ih =>
    have hstep : Synthesis I s
        {fun x => SortVsCheck.mux (x (α (Fin.last w))) (x (β (Fin.last w))) (c x)} (k + M) :=
      hc.trans (hB.mux _ _ _ _ (Or.inl (hin ⟨_, rfl⟩)) (Or.inl (hin ⟨_, rfl⟩)) (Or.inr rfl))
    have := ih (fun j => α j.castSucc) (fun j => β j.castSucc) hstep
    rw [show k + M * (w + 1) = k + M + M * w by ring]
    exact this

/-- `val (x ∘ α) ≤ val (x ∘ β)` for two `w+1`-bit words read from the inputs. -/
theorem le_synth {N w : ℕ} (α β : Fin (w + 1) → Fin N) {s : Set ((Fin N → Bool) → Bool)}
    (hin : inputs N ⊆ s) :
    Synthesis I s {fun x => decide (val (x ∘ α) ≤ val (x ∘ β))} (L + M * w) := by
  have h1 := hB.le1 s (fun x => x (α (Fin.last w))) (fun x => x (β (Fin.last w)))
    (hin ⟨_, rfl⟩) (hin ⟨_, rfl⟩)
  have := cmp_synth hB (fun j => α j.castSucc) (fun j => β j.castSucc) hin h1
  convert this using 2
  funext x
  rw [← show cmp (x ∘ α) (x ∘ β) true = decide (val (x ∘ α) ≤ val (x ∘ β)) by rw [cmp_eq]; rfl]
  simp only [cmp, SortVsCheck.mux, Function.comp]
  congr 1
  cases x (α (Fin.last w)) <;> cases x (β (Fin.last w)) <;> rfl

/-- The `i`-th adjacent comparison (true when out of range). -/
def adjLe {n w : ℕ} (i : ℕ) (x : Fin (n * w) → Bool) : Bool :=
  if h : i + 1 < n then decide (val (key x ⟨i, by omega⟩) ≤ val (key x ⟨i + 1, h⟩)) else true

/-- The first `k` adjacent comparisons all hold. -/
def allLe {n w : ℕ} (k : ℕ) (x : Fin (n * w) → Bool) : Bool :=
  decide (∀ i < k, adjLe (n := n) (w := w) i x = true)

omit hB in
theorem allLe_eq_sorted {n w : ℕ} (x : Fin (n * w) → Bool) :
    allLe (n := n) (n - 1) x = true ↔ SortedKeys x := by
  rw [sortedKeys_iff_adjacent]
  rw [allLe, decide_eq_true_iff]
  simp only [adjLe]
  constructor
  · intro h i hi
    have := h i (by omega)
    simpa [hi] using this
  · intro h i hi
    have hi' : i + 1 < n := by omega
    simpa [hi'] using h i hi'

theorem adjLe_synth {n w : ℕ} (i : ℕ) (h : i + 1 < n) :
    Synthesis I (inputs (n * (w + 1))) {adjLe (n := n) (w := w + 1) i} (L + M * w) := by
  have := le_synth hB (N := n * (w + 1)) (fun j => pos ⟨i, by omega⟩ j)
    (fun j => pos ⟨i + 1, h⟩ j) (s := inputs _) subset_rfl
  have e : adjLe (n := n) (w := w + 1) i =
      fun x => decide (val (x ∘ fun j => pos ⟨i, by omega⟩ j) ≤ val (x ∘ fun j => pos ⟨i + 1, h⟩ j)) := by
    funext x
    simp only [adjLe, h, ↓reduceDIte]
    rfl
  rw [e]
  exact this

theorem allLe_synth {n w : ℕ} (k : ℕ) (hk : k + 2 ≤ n) :
    Synthesis I (inputs (n * (w + 1))) {allLe (n := n) (w := w + 1) (k + 1)}
      ((k + 1) * (L + M * w) + k * A) := by
  induction k with
  | zero =>
    have := adjLe_synth hB (w := w) 0 (by omega : 0 + 1 < n)
    have e : allLe (n := n) (w := w + 1) (0 + 1) = adjLe 0 := by
      funext x; simp [allLe]
    rw [e, show (0 + 1) * (L + M * w) + 0 * A = L + M * w by ring]
    exact this
  | succ k ih =>
    have := (ih (by omega)).combine (adjLe_synth hB (w := w) (k + 1) (by omega)) (hB.and _ _)
    have e : allLe (n := n) (w := w + 1) (k + 1 + 1) =
        fun x => allLe (k + 1) x && adjLe (k + 1) x := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [allLe, decide_eq_true_iff, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h (k + 1) (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
        · exact h1 i h
        · exact h2
    rw [e, show (k + 1 + 1) * (L + M * w) + (k + 1) * A =
      (k + 1) * (L + M * w) + k * A + (L + M * w) + A by ring]
    exact this

/-- **Checker, exact count.** For `n ≥ 2` keys of `w ≥ 1` bits there is a checker with at most
`(n - 1) * (L + M * (w - 1)) + (n - 2) * A` gates. -/
theorem exists_checker {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit σ (n * w) 1, ChecksSorted I C ∧
      C.size ≤ (n - 1) * (L + M * (w - 1)) + (n - 2) * A := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨C, hC, hsize⟩ := (allLe_synth hB (n := n + 2) (w := w) n le_rfl).exists_circuit
  refine ⟨C, fun x => ?_, by simpa using hsize⟩
  rw [hC x, single_apply]
  exact allLe_eq_sorted x

/-- With at most one key, or zero-width keys, every input is sorted: one constant gate. -/
theorem exists_checker_degenerate {n w : ℕ} (h : n ≤ 1 ∨ w = 0) :
    ∃ C : Circuit σ (n * w) 1, ChecksSorted I C ∧ C.size ≤ 1 := by
  obtain ⟨C, hC, hsize⟩ := (hB.const (inputs (n * w))).exists_circuit
  refine ⟨C, fun x => ?_, hsize⟩
  rw [hC x, single_apply]
  refine iff_of_true rfl fun i j hij => ?_
  rcases h with h | rfl
  · have : i = j := by ext; omega
    rw [this]
  · rfl

end Generic

/-! ## The two standard bases -/

/-- One `B₂` gate applied to two available functions. -/
theorem b2_gate {N : ℕ} (f g : (Fin N → Bool) → Bool) (op : Bool → Bool → Bool) :
    Synthesis B2 {f, g} {fun x => op (f x) (g x)} 1 := by
  simpa using Synthesis.full_binary (Synthesis.of_mem (s := {f, g}) (by simp))
    (Synthesis.of_mem (by simp)) op

theorem basisCosts_B2 : BasisCosts B2 1 4 1 where
  const s := Synthesis.full_const true
  le1 s f g hf hg := by
    simpa using (Synthesis.of_mem hf).combine (Synthesis.of_mem hg) (b2_gate f g fun a b => !a || b)
  mux s f g h hf hg hh := by
    have hp := (Synthesis.of_mem hf).combine (Synthesis.of_mem hg) (b2_gate f g xor)
    have hq := (Synthesis.of_mem hh).combine (Synthesis.of_mem hg) (b2_gate h g xor)
    have hr := hp.combine hq (b2_gate _ _ and)
    have ho := (Synthesis.of_mem hh).combine hr (b2_gate _ _ xor)
    have e : (fun x => SortVsCheck.mux (f x) (g x) (h x)) =
        fun x => xor (h x) (xor (f x) (g x) && xor (h x) (g x)) := by
      funext x
      cases f x <;> cases g x <;> cases h x <;> rfl
    rw [e]
    exact ho
  and f g := b2_gate f g and

/-- **Statement 3 in `B₂`, exact count**: `(n-1)(4w-3) + (n-2)` gates. -/
theorem exists_checker_B2 {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      C.size ≤ (n - 1) * (4 * w - 3) + (n - 2) := by
  obtain ⟨C, hC, hs⟩ := exists_checker basisCosts_B2 hn hw
  exact ⟨C, hC, hs.trans (by
    have : 1 + 4 * (w - 1) = 4 * w - 3 := by omega
    rw [this, Nat.mul_one])⟩

/-- **Statement 3 in `B₂`**: a checker with at most `4 * n * w` gates. -/
theorem exists_checker_B2_linear {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧ C.size ≤ 4 * n * w := by
  have h1 : 1 ≤ n * w := Nat.mul_pos hn hw
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain ⟨C, hC, hs⟩ := exists_checker_degenerate basisCosts_B2 (n := n) (w := w) (Or.inl (by omega))
    exact ⟨C, hC, by nlinarith⟩
  · obtain ⟨C, hC, hs⟩ := exists_checker_B2 h hw
    refine ⟨C, hC, hs.trans ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    have e1 : 4 * (w + 1) - 3 = 4 * w + 1 := by omega
    have e2 : n + 2 - 1 = n + 1 := by omega
    have e3 : n + 2 - 2 = n := by omega
    rw [e1, e2, e3]
    nlinarith [Nat.zero_le (n * w)]

/-- One De Morgan AND/OR gate applied to two available functions. -/
theorem dm_and {N : ℕ} (f g : (Fin N → Bool) → Bool) :
    Synthesis DeMorgan {f, g} {fun x => f x && g x} 1 := by
  simpa [Boolean.interpretation] using Synthesis.binary (I := DeMorgan)
    (Synthesis.of_mem (f := f) (s := {f, g}) (by simp))
    (Synthesis.of_mem (f := g) (s := {f, g}) (by simp)) Boolean.Op.and

theorem dm_or {N : ℕ} (f g : (Fin N → Bool) → Bool) :
    Synthesis DeMorgan {f, g} {fun x => f x || g x} 1 := by
  simpa [Boolean.interpretation] using Synthesis.binary (I := DeMorgan)
    (Synthesis.of_mem (f := f) (s := {f, g}) (by simp))
    (Synthesis.of_mem (f := g) (s := {f, g}) (by simp)) Boolean.Op.or

theorem dm_not {N : ℕ} {s : Set ((Fin N → Bool) → Bool)} {f : (Fin N → Bool) → Bool}
    (hf : f ∈ s) : Synthesis DeMorgan s {fun x => !f x} 1 := by
  simpa [Boolean.interpretation] using (Synthesis.of_mem (I := DeMorgan) hf).unary Boolean.Op.not

theorem basisCosts_DeMorgan : BasisCosts DeMorgan 2 5 1 where
  const s := by
    simpa [Boolean.interpretation] using
      Synthesis.nullary (I := DeMorgan) (s := s) (Boolean.Op.const true) rfl
  le1 s f g hf hg := by
    simpa using (dm_not hf).combine (Synthesis.of_mem hg) (dm_or _ g)
  mux s f g h hf hg hh := by
    have hna := dm_not hf
    set na : (Fin _ → Bool) → Bool := fun x => !f x with hna_def
    have hg' : g ∈ s ∪ {na} := Or.inl hg
    have hh' : h ∈ s ∪ {na} := Or.inl hh
    have hn' : na ∈ s ∪ {na} := Or.inr rfl
    have t1 := (Synthesis.of_mem hn').combine (Synthesis.of_mem hg') (dm_and na g)
    have t2 := (Synthesis.of_mem hn').combine (Synthesis.of_mem hg') (dm_or na g)
    have t3 := t2.combine (Synthesis.of_mem hh') (dm_and _ h)
    have out := hna.trans (t1.combine t3 (dm_or _ _))
    have e : (fun x => SortVsCheck.mux (f x) (g x) (h x)) =
        fun x => (na x && g x) || ((na x || g x) && h x) := by
      funext x
      simp only [hna_def]
      cases f x <;> cases g x <;> cases h x <;> rfl
    rw [e]
    exact out
  and f g := dm_and f g

/-- **Statement 3 in the De Morgan basis, exact count**: `(n-1)(5w-3) + (n-2)` gates. -/
theorem exists_checker_DeMorgan {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ C : Circuit Boolean.signature (n * w) 1, ChecksSorted DeMorgan C ∧
      C.size ≤ (n - 1) * (5 * w - 3) + (n - 2) := by
  obtain ⟨C, hC, hs⟩ := exists_checker basisCosts_DeMorgan hn hw
  exact ⟨C, hC, hs.trans (by
    have : 2 + 5 * (w - 1) = 5 * w - 3 := by omega
    rw [this, Nat.mul_one])⟩

end SortVsCheck
