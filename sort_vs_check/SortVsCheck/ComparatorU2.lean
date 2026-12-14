module

public import SortVsCheck.CheckerExact
public import SortVsCheck.Tiny.Check22

/-!
# Two-key checkers over the XOR-free basis `U₂` (NOT the `B₂` statement)

**This file is about `U₂`, the binary basis without XOR and XNOR; it does NOT prove
`TwoKeyCheckerTarget` (the `B₂` statement).**

`U₂` = all 16 binary Boolean functions except `xor` and `xnor` (so constants, projections,
negations and all 8 AND-type gates `r ⊕ ((s ⊕ p) ∧ (t ⊕ q))` are included; `IsU2`,
`isU2_cases`). Each gate costs 1.

## What is proved (no `sorry`, no `native_decide`)

* `u2_two_kill` (the U₂ gate-elimination step, at the level of straight-line families `SLU`):
  fix a variable `t` on which a non-trivial function `f ∈ S` depends. If `f` stays non-trivial
  under both `t := 0` and `t := 1`, then for *some* constant `c` the restriction `t := c`
  loses at least **two** classes. (The constant is the one that makes the first gate reading `t`
  constant: in `U₂` every such gate is AND-type, so it has an absorbing value. Its successor
  then collapses too.)
* `checker_size_ge_u2`: every two-key `w`-bit checker over any fan-in-2 basis all of whose
  gates avoid XOR/XNOR (`U2Basis`; e.g. `u2Interpretation`) has at least `3 * w - 1` gates
  (`w ≥ 2`). This is **not** the target `4 * w - 3`: it equals it for `w = 2` only.
  The step is `N(w + 1) ≥ N(w) + 3`: the top bit of key 0 loses 2 classes (`u2_two_kill`),
  the top bit of key 1 loses 1 (`Mask.drop_one`), and the rest is the `w`-bit checker.

## Why the `B₂` statement is not reached, and why `4 * w - 3` is not reached here

* `B₂`: in `u2_inv` the only place where the basis matters is the case "one wire of the new gate
  is a class depending on `t` through the masking gate `g`, the other is independent of `t`".
  It needs a constant `c` with `g|_{t := c}` constant (`u2_absorb`). For the reader `g = t ⊕ h`
  of `B₂` there is none (`xor_no_absorb`): this is exactly the masked configuration of
  `Mask.masking_dichotomy`, which then yields only one class (`Mask.Masked.drop_one`).
* Paul's substitution `t := h ⊕ c` (a wire `h`) makes `g` constant, but the restricted checker
  can be 3 cheaper, not 2: with `t = a_top`, `y = b_top`, `R` the `(w-1)`-bit checker and
  `h = y ⊕ R` one gets `checker[t := h] = y ∧ R` (and `y ∨ R` for `h ⊕ 1`), of cost at most
  `cost(R) + 1 = 4w - 6` while the target for the checker is `4w - 3`; losing only 2 gates
  per step would need `4w - 5`. So the substitution does not close the induction for the
  checker (numeric check in the report, not a Lean theorem).
* Even in `U₂` the single-variable argument has a ceiling for this function: the recursion
  "lose 2 classes at an absorbing constant, 1 at any constant" evaluates on the exact
  restrictions of the comparator to `3 * w - 2` (w ≤ 4), i.e. 3 per bit layer, because after
  `a_top := c` the leftover function `y ∨ R` / `y ∧ R` costs only `1 + cost R`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

namespace U2

/-! ## The basis `U₂` -/

/-- A binary Boolean gate function belongs to `U₂`: it is neither XOR nor XNOR. -/
def IsU2 (op : Bool → Bool → Bool) : Prop := op ≠ xor ∧ op ≠ fun a b => !xor a b

instance : DecidablePred IsU2 := fun op => by unfold IsU2; infer_instance

/-- Every `U₂` gate is AND-type `r ⊕ ((s ⊕ p) ∧ (t ⊕ q))` or degenerate (depends on at most one
argument). -/
theorem isU2_cases {op : Bool → Bool → Bool} (h : IsU2 op) :
    (∃ r s t : Bool, ∀ p q, op p q = xor r (xor s p && xor t q)) ∨
    (∃ φ : Bool → Bool, ∀ p q, op p q = φ p) ∨ (∃ φ : Bool → Bool, ∀ p q, op p q = φ q) := by
  revert op; decide

/-- A `U₂` gate either has an absorbing value for its first argument, or ignores it. -/
theorem isU2_absorb {op : Bool → Bool → Bool} (h : IsU2 op) :
    (∃ c, op c false = op c true) ∨ (∀ a b, op a b = b) ∨ (∀ a b, op a b = !b) := by
  revert op; decide

theorem isU2_swap_comp {op : Bool → Bool → Bool} (h : IsU2 op) (ψ : Bool → Bool) :
    IsU2 (fun a b => op b (ψ a)) := by
  revert op ψ; decide

theorem isU2_comp_left {op : Bool → Bool → Bool} (h : IsU2 op) (φ : Bool → Bool) :
    IsU2 (fun a b => op (φ a) b) := by
  revert op φ; decide

/-- **Where `B₂` differs**: XOR has no absorbing value. -/
theorem xor_no_absorb : ¬∃ c : Bool, xor c false = xor c true := by decide

/-- The signature of `U₂`: every binary function except XOR and XNOR, arity 2. -/
def u2Signature : Signature where
  Op := {op : Bool → Bool → Bool // IsU2 op}
  Arity := fun _ => 2

/-- The interpretation of `u2Signature`. -/
def u2Interpretation : Interpretation u2Signature Bool :=
  fun op x => op.1 (x (0 : Fin 2)) (x (1 : Fin 2))

/-- Every operation of the interpretation, read as a binary function, is a `U₂` gate. -/
def U2Basis {σ : Signature} (I : Interpretation σ Bool) : Prop :=
  ∀ o : σ.Op, IsU2 (fun a b => I o (fun i => if i.val = 0 then a else b))

theorem u2Interpretation_basis : U2Basis u2Interpretation := by
  intro o
  have : (fun a b => u2Interpretation o (fun i : Fin (u2Signature.Arity o) =>
      if i.val = 0 then a else b)) = o.1 := by
    funext a b
    show o.1 (if (0 : Fin 2).val = 0 then a else b) (if (1 : Fin 2).val = 0 then a else b) = _
    simp
  rw [this]
  exact o.2

open scoped Classical

/-! ## Straight-line families over `U₂` -/

/-- Straight-line families all of whose gates are `U₂` gates. -/
inductive SLU {n : ℕ} : Finset (BF n) → Prop
  | empty : SLU ∅
  | step {S : Finset (BF n)} (op : Bool → Bool → Bool) (hop : IsU2 op) (u v : BF n) :
      SLU S → IsWire S u → IsWire S v → SLU (insert (fun x => op (u x) (v x)) S)

theorem SLU.toSL {n : ℕ} {S : Finset (BF n)} (h : SLU S) : SL S := by
  induction h with
  | empty => exact SL.empty
  | step op _ u v _ hu hv ih => exact SL.step op u v ih hu hv

/-- `U₂` families are closed under substitution of atoms for the variables. -/
theorem slu_comp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (h : SLU S) :
    SLU (S.image (precomp e)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact SLU.empty
  | step op hop u v _ hu hv ih =>
    rw [Finset.image_insert]
    exact SLU.step op hop (precomp e u) (precomp e v) ih (isWire_cmp e he hu) (isWire_cmp e he hv)

universe v

variable {σ : Signature.{v}}

/-- The gate functions of a fan-in-2 circuit over a `U₂` interpretation form a `U₂` family. -/
theorem slu_gateSet {n g : ℕ} (p : Program σ n g) (I : Interpretation σ Bool)
    (h : p.FanInAtMost 2) (hU : U2Basis I) : SLU (gateSet p I) := by
  induction p with
  | empty => simpa [gateSet] using (SLU.empty (n := n))
  | @gate g p line ih =>
    obtain ⟨hp, ha⟩ := h
    rw [gateSet_gate]
    let u : BF n := if h : 0 < σ.Arity line.op then p.wireFunction I (line.wires ⟨0, h⟩)
      else fun _ => false
    let v : BF n := if h : 1 < σ.Arity line.op then p.wireFunction I (line.wires ⟨1, h⟩)
      else fun _ => false
    have hu : IsWire (gateSet p I) u := by
      by_cases h : 0 < σ.Arity line.op
      · simp only [u, h, ↓reduceDIte]; exact isWire_wireFunction p I _
      · simp only [u, h, ↓reduceDIte]; exact Or.inl (Or.inl ⟨false, rfl⟩)
    have hv : IsWire (gateSet p I) v := by
      by_cases h : 1 < σ.Arity line.op
      · simp only [v, h, ↓reduceDIte]; exact isWire_wireFunction p I _
      · simp only [v, h, ↓reduceDIte]; exact Or.inl (Or.inl ⟨false, rfl⟩)
    have e : (p.gate line).gateFunction I (Fin.last g) =
        fun x => (fun a b => I line.op (fun i => if i.val = 0 then a else b)) (u x) (v x) := by
      rw [Program.gateFunction_gate_last]
      funext x
      unfold Line.eval
      congr 1
      funext i
      by_cases h0 : i.val = 0
      · have hpos : 0 < σ.Arity line.op := by have := i.isLt; omega
        have hi : i = ⟨0, hpos⟩ := Fin.ext h0
        simp only [u, hpos, hi, ↓reduceDIte, ↓reduceIte]
        rfl
      · have h1 : i.val = 1 := by have := i.isLt; omega
        have hpos : 1 < σ.Arity line.op := by have := i.isLt; omega
        have hi : i = ⟨1, hpos⟩ := Fin.ext h1
        simp only [v, hpos, hi, ↓reduceDIte]
        rfl
    rw [e]
    exact SLU.step _ (hU line.op) u v (ih hp) hu hv

/-! ## The `U₂` gate-elimination step -/

open Mask

/-- **One masking gate.** `g = op (z t) (h z)` is a `U₂` gate reading `t` and a wire `h` that does
not depend on `t`, and every non-trivial class of `S` depending on `t` is the class of `g`. -/
def Mono {m : ℕ} (t : Fin m) (S : Finset (BF m)) : Prop :=
  ∃ g ∈ S, ∃ (op : Bool → Bool → Bool) (h : BF m), IsU2 op ∧ IsWire S h ∧ IndepOf t h ∧
    g = (fun z => op (z t) (h z)) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
    ∀ f ∈ S, ¬Triv f → ¬IndepOf t f → norm f = norm g

theorem Mono.persist {m : ℕ} {t : Fin m} {S : Finset (BF m)} {T : BF m} (hM : Mono t S)
    (hT : Triv T ∨ IndepOf t T ∨ ∃ f ∈ S, norm f = norm T) : Mono t (insert T S) := by
  obtain ⟨g, hg, op, h, hop, hw, hI, hge, hgT, hgI, hall⟩ := hM
  refine ⟨g, Finset.mem_insert_of_mem hg, op, h, hop, isWire_insert T hw, hI, hge, hgT, hgI, ?_⟩
  intro f hf hfT hfI
  rcases Finset.mem_insert.1 hf with rfl | hf
  · rcases hT with hT | hT | ⟨f', hf', he⟩
    · exact absurd hT hfT
    · exact absurd hT hfI
    · have h1 : ¬Triv f' := fun h' => hfT ((triv_congr he).1 h')
      have h2 : ¬IndepOf t f' := fun h' => hfI (indepOf_congr he h')
      exact he.symm.trans (hall f' hf' h1 h2)
  · exact hall f hf hfT hfI

/-- In a one-gate masked family, `g` has an absorbing constant. -/
theorem Mono.absorb {m : ℕ} {t : Fin m} {S : Finset (BF m)} (hM : Mono t S) :
    ∃ g ∈ S, ∃ (c b : Bool), (∀ z, g (upd t c z) = b) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
      ∀ f ∈ S, ¬Triv f → ¬IndepOf t f → norm f = norm g := by
  obtain ⟨g, hg, op, h, hop, hw, hI, hge, hgT, hgI, hall⟩ := hM
  refine ⟨g, hg, ?_⟩
  rcases isU2_absorb hop with ⟨c, hc⟩ | hid | hneg
  · refine ⟨c, op c false, fun z => ?_, hgT, hgI, hall⟩
    rw [hge]
    show op (upd t c z t) (h (upd t c z)) = _
    rw [upd_same, hI z c]
    cases h z
    · rfl
    · exact hc.symm
  · exact absurd (fun z c => by rw [hge]; simp only [hid]; exact hI z c) hgI
  · exact absurd (fun z c => by rw [hge]; simp only [hneg]; rw [hI z c]) hgI

theorem two_of_collapse {m : ℕ} {t : Fin m} (c : Bool) {S : Finset (BF m)} {T : BF m}
    (hM : Mono t S) (hnew : ∀ f ∈ S, norm f ≠ norm T) (hTT : ¬Triv T)
    (hcol : Triv (precomp (upd t c) T) ∨ ∃ w, IsWire S w ∧
      norm (precomp (upd t c) T) = norm (precomp (upd t c) w)) :
    TwoKill t c (insert T S) := by
  obtain ⟨g, hg, op₀, h, hop, hw, hI, hge, hgT, hgI, hall⟩ := hM
  have hkg := kill_g c hw hI hge
  have gk : Triv (precomp (upd t c) g) ∨
      ∃ w ∈ insert T S, ¬Triv w ∧ norm w ≠ norm g ∧ norm w ≠ norm T ∧
        norm (precomp (upd t c) w) = norm (precomp (upd t c) g) := by
    rcases hkg with h' | ⟨w, hwS, hwT, hwI, hwe⟩
    · exact Or.inl h'
    · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwS, hwT,
        fun e => hgI (indepOf_congr e hwI), hnew w hwS, hwe⟩
  refine ⟨g, Finset.mem_insert_of_mem hg, T, Finset.mem_insert_self _ _, hgT, hTT,
    hnew g hg, ?_⟩
  rintro a (ha | ha)
  · rw [ha]; exact gk
  · rw [ha]
    rcases hcol with h' | ⟨w, hwW, hwe⟩
    · exact Or.inl h'
    · by_cases hwT : Triv w
      · exact Or.inl ((triv_congr hwe).2 (triv_cmp _ (upd_atom t c) hwT))
      · have hwS : w ∈ S := hwW.resolve_left fun ha => hwT (atom_triv ha)
        by_cases hwg : norm w = norm g
        · have e2 : norm (precomp (upd t c) T) = norm (precomp (upd t c) g) :=
            hwe.trans (cmp_congr _ hwg)
          rcases gk with h' | ⟨w', hw'S, hw'T, hw'1, hw'2, hw'e⟩
          · exact Or.inl ((triv_congr e2).2 h')
          · exact Or.inr ⟨w', hw'S, hw'T, hw'1, hw'2, hw'e.trans e2.symm⟩
        · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwS, hwT, hwg, hnew w hwS,
            hwe.symm⟩

/-- **The invariant along a `U₂` straight-line family.** Either no non-trivial gate depends on
`t`, or exactly one class depends on `t` and it is a single masking `U₂` gate, or some constant
kills two classes. -/
theorem u2_inv {m : ℕ} (t : Fin m) {S : Finset (BF m)} (hS : SLU S) :
    (∀ f ∈ S, Triv f ∨ IndepOf t f) ∨ Mono t S ∨ ∃ c, TwoKill t c S := by
  induction hS with
  | empty => exact Or.inl (by simp)
  | @step S op hop u v _ hu hv ih =>
    set T : BF m := fun x => op (u x) (v x) with hTdef
    rcases ih with hA | hB | ⟨c, hC⟩
    · -- no gate depends on `t` yet
      have wire : ∀ w, IsWire S w → IndepOf t w ∨ ∃ φ : Bool → Bool, w = fun z => φ (z t) := by
        intro w hw
        rcases hw with hw | hw
        · exact triv_dep t (atom_triv hw)
        · rcases hA w hw with h | h
          · exact triv_dep t h
          · exact Or.inl h
      by_cases hT : Triv T ∨ IndepOf t T
      · left
        intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hT
        · exact hA f hf
      · right; left
        push Not at hT
        obtain ⟨hTT, hTI⟩ := hT
        have build : ∀ (op' : Bool → Bool → Bool) (h : BF m), IsU2 op' → IsWire S h →
            IndepOf t h → T = (fun z => op' (z t) (h z)) → Mono t (insert T S) := by
          intro op' h hop' hw hI hTe
          refine ⟨T, Finset.mem_insert_self _ _, op', h, hop', isWire_insert T hw, hI, hTe, hTT,
            hTI, ?_⟩
          intro f hf hfT hfI
          rcases Finset.mem_insert.1 hf with rfl | hf
          · rfl
          · exact absurd ((hA f hf).resolve_left hfT) hfI
        rcases wire u hu with hui | ⟨φ, rfl⟩ <;> rcases wire v hv with hvi | ⟨ψ, rfl⟩
        · exact absurd (indepOf_op op u v hui hvi) hTI
        · exact build (fun a b => op b (ψ a)) u (isU2_swap_comp hop ψ) hu hui rfl
        · exact build (fun a b => op (φ a) b) v (isU2_comp_left hop φ) hv hvi rfl
        · exact absurd (triv_comp (fun a => op (φ a) (ψ a)) (triv_proj t)) hTT
    · -- one masking gate so far
      by_cases hTT : Triv T
      · exact Or.inr (Or.inl (hB.persist (Or.inl hTT)))
      by_cases hTI : IndepOf t T
      · exact Or.inr (Or.inl (hB.persist (Or.inr (Or.inl hTI))))
      by_cases hold : ∃ f ∈ S, norm f = norm T
      · exact Or.inr (Or.inl (hB.persist (Or.inr (Or.inr hold))))
      right; right
      have hnew : ∀ f ∈ S, norm f ≠ norm T := fun f hf e => hold ⟨f, hf, e⟩
      have wire : ∀ w, IsWire S w → IndepOf t w ∨ (∃ φ : Bool → Bool, w = fun z => φ (z t)) ∨
          (w ∈ S ∧ ¬Triv w ∧ ¬IndepOf t w) := by
        intro w hw'
        by_cases hwT : Triv w
        · exact (triv_dep t hwT).imp id Or.inl
        · by_cases hwI : IndepOf t w
          · exact Or.inl hwI
          · exact Or.inr (Or.inr ⟨hw'.resolve_left fun ha => hwT (atom_triv ha), hwT, hwI⟩)
      -- a literal of `t` against any wire: collapse for every constant
      have lit : ∀ (op' : Bool → Bool → Bool) (φ : Bool → Bool) (w : BF m), IsWire S w →
          T = (fun z => op' (φ (z t)) (w z)) → ∃ c, TwoKill t c (insert T S) := by
        intro op' φ w hwW hTe
        refine ⟨false, two_of_collapse false hB hnew hTT ?_⟩
        have e : precomp (upd t false) T =
            fun z => op' (φ false) (precomp (upd t false) w z) := by
          rw [hTe]; funext z; simp [precomp]
        rw [e]
        rcases comp_bool (op' (φ false)) (precomp (upd t false) w) with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr ⟨w, hwW, h'⟩
      -- the masking gate has an absorbing constant `c`: gates reading `g` collapse
      obtain ⟨g, hg, c, b₀, hgc, hgT, hgI, hd⟩ := hB.absorb
      have dep : ∀ w, (w ∈ S ∧ ¬Triv w ∧ ¬IndepOf t w) → ∃ ψ : Bool → Bool,
          w = fun z => ψ (g z) := by
        rintro w ⟨h1, h2, h3⟩
        rcases norm_eq_cases (hd w h1 h2 h3) with rfl | rfl
        · exact ⟨id, rfl⟩
        · exact ⟨fun a => !a, rfl⟩
      have one : ∀ (op' : Bool → Bool → Bool) (ψ : Bool → Bool) (w : BF m), IsWire S w →
          T = (fun z => op' (w z) (ψ (g z))) → ∃ c, TwoKill t c (insert T S) := by
        intro op' ψ w hwW hTe
        refine ⟨c, two_of_collapse c hB hnew hTT ?_⟩
        have e : precomp (upd t c) T = fun z => op' (precomp (upd t c) w z) (ψ b₀) := by
          rw [hTe]; funext z; simp [precomp, hgc]
        rw [e]
        rcases comp_bool (fun a => op' a (ψ b₀)) (precomp (upd t c) w) with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr ⟨w, hwW, h'⟩
      rcases wire u hu with hui | ⟨φ, hφ⟩ | hud
      · rcases wire v hv with hvi | ⟨ψ, hψ⟩ | hvd
        · exact absurd (indepOf_op op u v hui hvi) hTI
        · exact lit (fun a b => op b a) ψ u hu (by rw [hTdef, hψ])
        · obtain ⟨ψ, hψ⟩ := dep v hvd
          exact one op ψ u hu (by rw [hTdef, hψ])
      · exact lit op φ v hv (by rw [hTdef, hφ])
      · rcases wire v hv with hvi | ⟨ψ, hψ⟩ | hvd
        · obtain ⟨ψ, hψ⟩ := dep u hud
          exact one (fun a b => op b a) ψ v hv (by rw [hTdef, hψ])
        · exact lit (fun a b => op b a) ψ u hu (by rw [hTdef, hψ])
        · obtain ⟨ψ, hψ⟩ := dep u hud
          obtain ⟨χ, hχ⟩ := dep v hvd
          exfalso
          have e : T = fun z => (fun a => op (ψ a) (χ a)) (g z) := by rw [hTdef, hψ, hχ]
          rcases comp_bool (fun a => op (ψ a) (χ a)) g with h' | h'
          · exact hTT (Or.inl (by rw [e]; exact h'))
          · exact hnew g hg (by rw [e]; exact h'.symm)
    · exact Or.inr (Or.inr ⟨c, TwoKill.mono _ hC⟩)

/-- **The `U₂` elimination step.** Let `S` be a `U₂` straight-line family containing a
non-trivial function `f` that depends on `t` and stays non-trivial under both `t := 0` and
`t := 1`. Then some constant `c` makes the restriction `t := c` lose two classes. -/
theorem u2_two_kill {m : ℕ} {S : Finset (BF m)} (hS : SLU S) (t : Fin m) {f : BF m}
    (hf : f ∈ S) (hfT : ¬Triv f) (hfI : ¬IndepOf t f)
    (hc : ∀ c, ¬Triv (precomp (upd t c) f)) :
    ∃ c, N (S.image (precomp (upd t c))) + 2 ≤ N S := by
  rcases u2_inv t hS with hA | hB | ⟨c, hC⟩
  · rcases hA f hf with h | h
    · exact absurd h hfT
    · exact absurd h hfI
  · obtain ⟨g, hg, c, b₀, hgc, hgT, hgI, hd⟩ := Mono.absorb hB
    exfalso
    apply hc c
    have e : precomp (upd t c) g = fun _ => b₀ := funext fun z => hgc z
    exact (triv_congr (cmp_congr _ (hd f hf hfT hfI))).2 (by rw [e]; exact Or.inl ⟨b₀, rfl⟩)
  · exact ⟨c, hC.drop⟩

/-! ## The two-key comparator and its restrictions -/

/-- The two-key sortedness function on `w`-bit keys. -/
def Fn (w : ℕ) : BF (2 * w) := fun x => decide (SortedKeys x)

theorem sortedKeys_two {w : ℕ} (x : Fin (2 * w) → Bool) :
    SortedKeys x ↔ val (key x 0) ≤ val (key x 1) := by
  unfold SortedKeys
  constructor
  · intro h; exact h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h
    · exact absurd hij (by decide)
    · exact le_rfl

/-- Prepend the bit `c` to both keys. -/
def embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) : Fin (2 * (w + 1)) → Bool :=
  ofKeys fun i => Fin.cons (α := fun _ => Bool) c (key z i)

@[simp] theorem embc_zero (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) :
    embc c w z (pos i 0) = c := by
  simp [embc]

@[simp] theorem embc_succ (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) (j : Fin w) :
    embc c w z (pos i j.succ) = z (pos i j) := by
  simp [embc, key]

theorem embc_atom (c : Bool) (w : ℕ) (p : Fin (2 * (w + 1))) : Atom (fun z => embc c w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero => exact Or.inl ⟨c, by funext z; simp⟩
  | succ j => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem val_key_embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) :
    val (key (embc c w z) i) = c.toNat * 2 ^ w + val (key z i) := by
  rw [val_cons]
  simp [key]
  rfl

theorem Fn_embc (c : Bool) (w : ℕ) : precomp (embc c w) (Fn (w + 1)) = Fn w := by
  funext z
  rw [Bool.eq_iff_iff]
  simp only [precomp, Fn, decide_eq_true_eq]
  simp [sortedKeys_two, val_key_embc]

/-- Top bits `(0, 1)`: the first key is smaller. -/
theorem Fn_lt {w : ℕ} {z : Fin (2 * (w + 1)) → Bool} (h0 : z (pos 0 0) = false)
    (h1 : z (pos 1 0) = true) : Fn (w + 1) z = true := by
  simp only [Fn, decide_eq_true_eq]
  exact (sortedKeys_two z).2 (val_key_lt h0 h1).le

/-- Top bits `(1, 0)`: the first key is larger. -/
theorem Fn_gt {w : ℕ} {z : Fin (2 * (w + 1)) → Bool} (h0 : z (pos 0 0) = true)
    (h1 : z (pos 1 0) = false) : Fn (w + 1) z = false := by
  have := val_key_lt h1 h0
  simp only [Fn, decide_eq_false_iff_not]
  rw [sortedKeys_two]
  omega

theorem Fn_one_not_triv : ¬Triv (Fn 1) := fun hT =>
  triv_dep_unique hT (i := (0 : Fin (2 * 1))) (j := 1) (by decide)
    (z := fun _ => false) (c := true) (z' := fun p => decide (p.val = 0)) (c' := true)
    (by decide +kernel) (by decide +kernel)

theorem Fn_not_triv : ∀ w : ℕ, 1 ≤ w → ¬Triv (Fn w)
  | 0, h => absurd h (by omega)
  | 1, _ => Fn_one_not_triv
  | w + 2, _ => fun hT => by
    have := triv_cmp (embc false (w + 1)) (embc_atom false (w + 1)) hT
    rw [Fn_embc] at this
    exact Fn_not_triv (w + 1) (by omega) this

theorem pos_top_ne (w : ℕ) : (pos 1 0 : Fin (2 * (w + 1))) ≠ pos 0 0 := fun h =>
  absurd (pos_injective h).1 (by decide)

theorem upd_t_embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) :
    upd (pos 0 0 : Fin (2 * (w + 1))) c (embc c w z) = embc c w z :=
  upd_eq_self (embc_zero c w z 0)

theorem upd_y_embc (c : Bool) (w : ℕ) (z : Fin (2 * w) → Bool) :
    upd (pos 1 0 : Fin (2 * (w + 1))) c (embc c w z) = embc c w z :=
  upd_eq_self (embc_zero c w z 1)

/-- Fixing the top bit of key 0 to `c`, then of key 1 to `c`, then substituting the lower bits,
gives the `w`-bit comparator. -/
theorem Fn_restrict_two (c : Bool) (w : ℕ) :
    precomp (embc c w) (precomp (upd (pos 1 0 : Fin (2 * (w + 1))) c)
      (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1)))) = Fn w := by
  rw [← Fn_embc c w]
  funext z
  simp only [precomp]
  rw [upd_y_embc, upd_t_embc]

theorem Fn_restrict_one (c : Bool) (w : ℕ) :
    precomp (embc c w) (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1))) = Fn w := by
  rw [← Fn_embc c w]
  funext z
  simp only [precomp]
  rw [upd_t_embc]

theorem Fn_const_false (w : ℕ) : Fn w (fun _ => false) = true := by
  have hk : ∀ i, key (fun _ : Fin (2 * w) => false) i = fun _ => false := fun i => rfl
  simp [Fn, sortedKeys_two, hk, val_const_false]

theorem Fn_dep_top (w : ℕ) : ¬IndepOf (pos 0 0 : Fin (2 * (w + 1))) (Fn (w + 1)) := by
  intro h
  have h1 := h (fun p => decide (p = pos 0 0)) false
  have e : upd (pos 0 0 : Fin (2 * (w + 1))) false (fun p => decide (p = pos 0 0)) =
      fun _ => false := by
    funext p
    by_cases hp : p = pos 0 0
    · subst hp; simp [upd]
    · simp [upd, hp]
  rw [e, Fn_const_false, Fn_gt (by simp) (by simp [pos_top_ne w])] at h1
  exact Bool.noConfusion h1

/-- After `a_top := c`, the leftover function still depends on the top bit of key 1. -/
theorem Fn_dep_second (c : Bool) {w : ℕ} (hw : 1 ≤ w) :
    ¬IndepOf (pos 1 0 : Fin (2 * (w + 1)))
      (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1))) := by
  intro h
  apply Fn_not_triv w hw
  refine Or.inl ⟨!c, ?_⟩
  funext z
  have h1 := h (embc c w z) (!c)
  simp only [precomp] at h1
  rw [upd_t_embc] at h1
  have e1 : Fn (w + 1) (embc c w z) = Fn w z := congrFun (Fn_embc c w) z
  have e2 : Fn (w + 1) (upd (pos 0 0 : Fin (2 * (w + 1))) c
      (upd (pos 1 0 : Fin (2 * (w + 1))) (!c) (embc c w z))) = !c := by
    have a1 : (upd (pos 0 0 : Fin (2 * (w + 1))) c
        (upd (pos 1 0 : Fin (2 * (w + 1))) (!c) (embc c w z))) (pos 0 0) = c := by simp
    have a2 : (upd (pos 0 0 : Fin (2 * (w + 1))) c
        (upd (pos 1 0 : Fin (2 * (w + 1))) (!c) (embc c w z))) (pos 1 0) = !c := by
      simp [upd, pos_top_ne w]
    cases c
    · exact Fn_lt a1 a2
    · exact Fn_gt a1 a2
  rw [e2, e1] at h1
  exact h1.symm

/-! ## The bound `3w - 1` over `U₂` -/

/-- A `U₂` straight-line family containing the `w`-bit two-key comparator, `w ≥ 2`, has at least
`3 w - 1` non-trivial classes. **XOR-free basis `U₂`; this is not a `B₂` statement and not the
target `4 w - 3`.** -/
theorem u2_checker_bound : ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * w)), SLU S → Fn w ∈ S →
    3 * w - 1 ≤ N S := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => intro S hS hF; simpa using Chk22.five_N hS.toSL hF
  | succ w hw ih =>
    intro S hS hF
    have hnt : ∀ c, ¬Triv (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1))) := by
      intro c hT
      have := triv_cmp (embc c w) (embc_atom c w) hT
      rw [Fn_restrict_one] at this
      exact Fn_not_triv w (by omega) this
    obtain ⟨c, h1⟩ := u2_two_kill hS (pos 0 0) hF (Fn_not_triv (w + 1) (by omega))
      (Fn_dep_top w) hnt
    have hS1 := slu_comp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (upd_atom _ _) hS
    have hf1 : precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c) (Fn (w + 1)) ∈
        S.image (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c)) := Finset.mem_image_of_mem _ hF
    have h2 := Mask.drop_one hS1.toSL (pos 1 0 : Fin (2 * (w + 1))) c
      ⟨_, hf1, hnt c, Fn_dep_second c (by omega)⟩
    have hS2 := slu_comp (upd (pos 1 0 : Fin (2 * (w + 1))) c) (upd_atom _ _) hS1
    have hS3 := slu_comp (embc c w) (embc_atom c w) hS2
    have h3 := N_cmp_le (embc c w) (embc_atom c w)
      ((S.image (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c))).image
        (precomp (upd (pos 1 0 : Fin (2 * (w + 1))) c)))
    have hm : Fn w ∈ ((((S.image (precomp (upd (pos 0 0 : Fin (2 * (w + 1))) c))).image
        (precomp (upd (pos 1 0 : Fin (2 * (w + 1))) c))).image (precomp (embc c w)))) := by
      rw [← Fn_restrict_two c w]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hf1)
    have := ih _ hS3 hm
    omega

/-- **Two-key checkers over any fan-in-2 XOR-free basis have at least `3 w - 1` gates**
(`w ≥ 2`; `U₂`, not `B₂`; the target `4 w - 3` is only reached for `w = 2`). -/
theorem checker_size_ge_u2_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool)
    (hU : U2Basis I) {w : ℕ} (hw : 2 ≤ w) (C : Circuit σ (2 * w) 1) (hC : C.FanInAtMost 2)
    (h : ChecksSorted I C) : 3 * w - 1 ≤ C.size := by
  have hw' : Fn w = C.program.wireFunction I (C.outputs 0) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Fn, decide_eq_true_eq]
    exact (h x).symm
  have hmem : Fn w ∈ gateSet C.program I := by
    have := isWire_wireFunction C.program I (C.outputs 0)
    rw [← hw'] at this
    exact this.resolve_left fun ha => Fn_not_triv w (by omega) (atom_triv ha)
  have hb := u2_checker_bound w hw _ (slu_gateSet C.program I hC hU) hmem
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

/-- **Two-key `w`-bit checker in the basis `U₂` (all binary gates except XOR/XNOR): at least
`3 w - 1` gates** (`w ≥ 2`). Not the `B₂` statement `TwoKeyCheckerTarget`; `3 w - 1 < 4 w - 3`
for `w ≥ 3`. -/
theorem checker_size_ge_u2 {w : ℕ} (hw : 2 ≤ w) (C : Circuit u2Signature (2 * w) 1)
    (h : ChecksSorted u2Interpretation C) : 3 * w - 1 ≤ C.size :=
  checker_size_ge_u2_of_fanIn u2Interpretation u2Interpretation_basis hw C
    (Circuit.fanInAtMost_of_arity_le (fun _ => le_rfl) C) h

end U2

end SortVsCheck
