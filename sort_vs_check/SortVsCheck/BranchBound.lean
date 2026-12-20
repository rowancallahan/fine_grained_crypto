module

public import SortVsCheck.AstraSplit

/-!
# First branching vertices: `size ≥ m + |S| - r`

Astra's argument (`data/astra/SPLIT.md`), formalised by induction on the last gate instead of
paths. For a program `p` with a list `P` of output ports (repeats allowed):

* `E`: inputs on which the port tuple depends (`Ess`);
* `S ⊆ E`: inputs that influence at least two ports, counted with repetition (`Two`), such that
  any two of them, with all other inputs fixed, give three distinct tuples (`Three`).

Then `|E| + |S| ≤ size + |P|` (`branch_bound`). For the pair `{[a≤b],[b≤c]}` take `E` all `3w`
inputs and `S` the `w` middle-key bits: `size ≥ 4w - 2`, i.e. `TwoCmpNoShareOpen 0`
(`twoCmpNoShare_zero`).
-/

@[expose] public section

namespace SortVsCheck.JobCosts
open Cslib.Circuits
open Classical

/-- The full binary basis. -/
abbrev Sig2 : Signature := fullSignature 2 Bool

variable {n : ℕ}

/-- The values on the port list. -/
def tup {g : ℕ} (p : Program Sig2 n g) (P : List (Wire n g)) (x : Fin n → Bool) : List Bool :=
  P.map (p.trace B2 x)

/-- `x`, `y` agree off `i`. -/
def Off1 (i : Fin n) (x y : Fin n → Bool) : Prop := ∀ q, q ≠ i → x q = y q

/-- `x`, `y` agree off `i`, `j`. -/
def Off2 (i j : Fin n) (x y : Fin n → Bool) : Prop := ∀ q, q ≠ i → q ≠ j → x q = y q

/-- Input `i` influences wire `u`. -/
def InflW {g : ℕ} (p : Program Sig2 n g) (i : Fin n) (u : Wire n g) : Prop :=
  ∃ x y, Off1 i x y ∧ p.trace B2 x u ≠ p.trace B2 y u

/-- The port tuple depends on input `i`. -/
def Ess {g : ℕ} (p : Program Sig2 n g) (P : List (Wire n g)) (i : Fin n) : Prop :=
  ∃ x y, Off1 i x y ∧ tup p P x ≠ tup p P y

/-- Input `i` influences at least two ports (with repetition). -/
def Two {g : ℕ} (p : Program Sig2 n g) (P : List (Wire n g)) (i : Fin n) : Prop :=
  2 ≤ P.countP (fun u => decide (InflW p i u))

/-- With everything but `i`, `j` fixed, three distinct tuples occur. -/
def Three {g : ℕ} (p : Program Sig2 n g) (P : List (Wire n g)) (i j : Fin n) : Prop :=
  ∃ x y z, Off2 i j x y ∧ Off2 i j x z ∧
    tup p P x ≠ tup p P y ∧ tup p P x ≠ tup p P z ∧ tup p P y ≠ tup p P z

theorem tup_eq_iff {g : ℕ} (p : Program Sig2 n g) (P : List (Wire n g)) (x y : Fin n → Bool) :
    tup p P x = tup p P y ↔ ∀ u ∈ P, p.trace B2 x u = p.trace B2 y u := by
  unfold tup; exact List.map_inj_left

/-- A non-influencing input never changes the wire. -/
theorem noInfl1 {g : ℕ} {p : Program Sig2 n g} {i : Fin n} {u : Wire n g} (h : ¬ InflW p i u)
    {x y : Fin n → Bool} (hxy : Off1 i x y) : p.trace B2 x u = p.trace B2 y u := by
  by_contra hne; exact h ⟨x, y, hxy, hne⟩

theorem noInfl2 {g : ℕ} {p : Program Sig2 n g} {i j : Fin n} {u : Wire n g} (hi : ¬ InflW p i u)
    (hj : ¬ InflW p j u) {x y : Fin n → Bool} (hxy : Off2 i j x y) :
    p.trace B2 x u = p.trace B2 y u := by
  let m := Function.update x i (y i)
  have h1 : Off1 i x m := fun q hq => by simp [m, hq]
  have h2 : Off1 j m y := fun q hq => by
    by_cases hqi : q = i
    · subst hqi; simp [m]
    · simp [m, hqi, hxy q hqi hq]
  exact (noInfl1 hi h1).trans (noInfl1 hj h2)

/-! ### The last gate -/

/-- Lower a wire below the last gate (`none` for the last gate itself). -/
def down {g : ℕ} : Wire n (g + 1) → Option (Wire n g)
  | .input i => some (.input i)
  | .gate j => if h : j.val < g then some (.gate ⟨j.val, h⟩) else none

/-- The last gate's wire. -/
def lastW (g : ℕ) : Wire n (g + 1) := .gate (Fin.last g)

theorem down_castSucc {g : ℕ} (v : Wire n g) : down v.castSucc = some v := by
  cases v with
  | input i => rfl
  | gate j => simp [down, Wire.castSucc, j.isLt]

theorem down_eq_some {g : ℕ} {u : Wire n (g + 1)} {v : Wire n g} (h : down u = some v) :
    u = v.castSucc := by
  cases u with
  | input i => simp [down] at h; subst h; rfl
  | gate j =>
    simp only [down] at h
    split_ifs at h with hj
    · cases h; simp [Wire.castSucc]

theorem down_eq_none {g : ℕ} {u : Wire n (g + 1)} (h : down u = none) : u = lastW g := by
  cases u with
  | input i => simp [down] at h
  | gate j =>
    simp only [down] at h
    split_ifs at h with hj
    simp only [lastW]; congr 1; exact Fin.ext (by have := j.isLt; simp; omega)

theorem down_last (g : ℕ) : down (lastW (n := n) g) = none := by simp [down, lastW]

theorem trace_castSucc {g : ℕ} (p : Program Sig2 n g) (line : Line Sig2 n g) (x : Fin n → Bool)
    (v : Wire n g) : (p.gate line).trace B2 x v.castSucc = p.trace B2 x v :=
  Program.trace_gate_castSucc p line B2 x v

theorem trace_last {g : ℕ} (p : Program Sig2 n g) (line : Line Sig2 n g) (x : Fin n → Bool) :
    (p.gate line).trace B2 x (lastW g) = B2 line.op (fun t => p.trace B2 x (line.wires t)) := by
  show (p.gate line).eval B2 x (Fin.last g) = _
  rw [Program.eval_gate_last]; rfl

/-- The last gate's value is a function of its argument wires. -/
theorem trace_last_congr {g : ℕ} (p : Program Sig2 n g) (line : Line Sig2 n g) {x y : Fin n → Bool}
    (h : ∀ t, p.trace B2 x (line.wires t) = p.trace B2 y (line.wires t)) :
    (p.gate line).trace B2 x (lastW g) = (p.gate line).trace B2 y (lastW g) := by
  rw [trace_last, trace_last]; congr 1; funext t; exact h t

theorem arity_le_two (op : Sig2.Op) : Sig2.Arity op ≤ 2 := by
  cases op <;> simp [Sig2, fullSignature]

/-- Split a count over a port list into the lowered ports and the copies of the last gate. -/
theorem countP_split {g : ℕ} (φ : Wire n (g + 1) → Bool) (ψ : Wire n g → Bool)
    (h : ∀ v, φ v.castSucc = ψ v) : ∀ P : List (Wire n (g + 1)),
    P.countP φ = (P.filterMap down).countP ψ + P.count (lastW g) * (if φ (lastW g) then 1 else 0)
  | [] => by simp
  | u :: P => by
    have ih := countP_split φ ψ h P
    rcases hd : down u with _ | v
    · have hu := down_eq_none hd; subst hu
      simp only [List.countP_cons, List.filterMap_cons, hd, List.count_cons_self]
      rw [ih]; split_ifs <;> ring
    · have hu := down_eq_some hd; subst hu
      have hne : v.castSucc ≠ lastW (n := n) g := fun e => by
        have := congrArg down e; rw [down_castSucc, down_last] at this; cases this
      simp only [List.countP_cons, List.filterMap_cons, hd, h, List.count_cons, beq_iff_eq, hne,
        if_false, Nat.add_zero]
      rw [ih]; split_ifs <;> ring

/-! ### Base case: no gates -/

theorem sum_count_le {α : Type*} [DecidableEq α] (f : Fin n → α) (hf : Function.Injective f)
    (E : Finset (Fin n)) : ∀ P : List α, ∑ i ∈ E, P.count (f i) ≤ P.length
  | [] => by simp
  | a :: P => by
    have ih := sum_count_le f hf E P
    have h1 : ∑ i ∈ E, (if a = f i then 1 else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      apply Finset.card_le_one.2
      intro i hi j hj
      simp only [Finset.mem_filter] at hi hj
      exact hf (hi.2.symm.trans hj.2)
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons]
    omega

theorem base_bound (P : List (Wire n 0)) (E S : Finset (Fin n)) (hSE : S ⊆ E)
    (hE : ∀ i ∈ E, Ess (Program.empty : Program Sig2 n 0) P i)
    (hS : ∀ i ∈ S, Two (Program.empty : Program Sig2 n 0) P i) :
    E.card + S.card ≤ 0 + P.length := by
  have wire_inp : ∀ u : Wire n 0, u = .input (match u with | .input i => i | .gate j => j.elim0) := by
    intro u; cases u with
    | input i => rfl
    | gate j => exact j.elim0
  -- influence on a port means the port is that input
  have infl : ∀ i (u : Wire n 0), InflW (Program.empty : Program Sig2 n 0) i u → u = .input i := by
    intro i u ⟨x, y, hxy, hne⟩
    cases u with
    | input k =>
      by_contra hk
      exact hne (by simpa using hxy k (fun e => hk (by rw [e])))
    | gate j => exact j.elim0
  have hc1 : ∀ i ∈ E, 1 ≤ P.count (.input i) := by
    intro i hi
    obtain ⟨x, y, hxy, hne⟩ := hE i hi
    by_contra h0
    apply hne
    rw [tup_eq_iff]
    intro u hu
    have hui : u ≠ .input i := fun e => h0 (by rw [e] at hu; exact List.count_pos_iff.2 hu)
    cases u with
    | input k => simpa using hxy k (fun e => hui (by rw [e]))
    | gate j => exact j.elim0
  have hc2 : ∀ i ∈ S, 2 ≤ P.count (.input i) := by
    intro i hi
    refine (hS i hi).trans ?_
    rw [List.count_eq_countP]
    apply List.countP_mono_left
    intro u _ h
    simpa using infl i u (by simpa using h)
  have hsum := sum_count_le (fun i : Fin n => (Wire.input i : Wire n 0))
    (fun a b h => by cases h; rfl) E P
  have hlow : ∑ i ∈ E, (1 + if i ∈ S then 1 else 0) ≤ ∑ i ∈ E, P.count (.input i) := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with h
    · exact hc2 i h
    · simpa using hc1 i hi
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hlow
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id] at hlow
  have : (E.filter (· ∈ S)).card = S.card := by
    congr 1; ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSE h, h⟩⟩
  omega

/-! ### One step: remove the last gate -/

theorem step_bound {g : ℕ} (p : Program Sig2 n g) (line : Line Sig2 n g)
    (ih : ∀ (P : List (Wire n g)) (E S : Finset (Fin n)), S ⊆ E → (∀ i ∈ E, Ess p P i) →
      (∀ i ∈ S, Two p P i) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Three p P i j) → E.card + S.card ≤ g + P.length)
    (P : List (Wire n (g + 1))) (E S : Finset (Fin n)) (hSE : S ⊆ E)
    (hE : ∀ i ∈ E, Ess (p.gate line) P i) (hS : ∀ i ∈ S, Two (p.gate line) P i)
    (h3 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Three (p.gate line) P i j) :
    E.card + S.card ≤ (g + 1) + P.length := by
  set pp := p.gate line
  set L := lastW (n := n) g
  set Q := P.filterMap down
  set A := List.ofFn line.wires
  set c := P.count L
  set P' := if c = 0 then Q else Q ++ A
  have hQP' : ∀ v ∈ Q, v ∈ P' := fun v hv => by
    simp only [P']; split_ifs <;> simp [hv]
  have hAP' : 1 ≤ c → ∀ t, line.wires t ∈ P' := fun hc t => by
    simp only [P', show c ≠ 0 by omega, if_false, List.mem_append]
    exact Or.inr (List.mem_ofFn.2 ⟨t, rfl⟩)
  -- (F1) the old tuple factors through the new one
  have factor : ∀ x y, tup p P' x = tup p P' y → tup pp P x = tup pp P y := by
    intro x y h
    rw [tup_eq_iff] at h ⊢
    intro u hu
    rcases hd : down u with _ | v
    · have hu' := down_eq_none hd
      subst hu'
      have hc : 1 ≤ c := List.count_pos_iff.2 hu
      exact trace_last_congr p line fun t => h _ (hAP' hc t)
    · have hu' := down_eq_some hd
      subst hu'
      rw [trace_castSucc, trace_castSucc]
      exact h v (hQP' v (List.mem_filterMap.2 ⟨_, hu, hd⟩))
  have hEss : ∀ i ∈ E, Ess p P' i := fun i hi => by
    obtain ⟨x, y, hxy, hne⟩ := hE i hi
    exact ⟨x, y, hxy, fun h => hne (factor x y h)⟩
  have hThree : ∀ i j, Three pp P i j → Three p P' i j := fun i j ⟨x, y, z, h1, h2, a, b, d⟩ =>
    ⟨x, y, z, h1, h2, fun h => a (factor _ _ h), fun h => b (factor _ _ h),
      fun h => d (factor _ _ h)⟩
  -- influence through the last gate
  have inflC : ∀ i v, InflW pp i v.castSucc ↔ InflW p i v := fun i v => by
    simp only [InflW, pp, trace_castSucc]
  have inflL : ∀ i, InflW pp i L → ∃ t, InflW p i (line.wires t) := by
    intro i ⟨x, y, hxy, hne⟩
    by_contra hall
    push_neg at hall
    exact hne (trace_last_congr p line fun t => noInfl1 (hall t) hxy)
  -- counts
  have hlen : P.length = Q.length + c := by
    have := countP_split (n := n) (g := g) (fun _ => true) (fun _ => true) (fun _ => rfl) P
    simpa [List.countP_true] using this
  have hAlen : A.length ≤ 2 := by simp only [A, List.length_ofFn]; exact arity_le_two _
  have hlen' : P'.length = if c = 0 then Q.length else Q.length + A.length := by
    simp only [P']; split_ifs <;> simp
  have hcnt : ∀ i, P.countP (fun u => decide (InflW pp i u)) =
      Q.countP (fun v => decide (InflW p i v)) + c * (if InflW pp i L then 1 else 0) := by
    intro i
    have := countP_split (fun u => decide (InflW pp i u)) (fun v => decide (InflW p i v))
      (fun v => by simp [inflC]) P
    simpa using this
  have hcnt' : ∀ i, P'.countP (fun v => decide (InflW p i v)) =
      if c = 0 then Q.countP (fun v => decide (InflW p i v))
      else Q.countP (fun v => decide (InflW p i v)) + A.countP (fun v => decide (InflW p i v)) := by
    intro i; simp only [P']; split_ifs <;> simp [List.countP_append]
  have hAcnt : ∀ i, InflW pp i L → 1 ≤ A.countP (fun v => decide (InflW p i v)) := by
    intro i hL
    obtain ⟨t, ht⟩ := inflL i hL
    exact List.countP_pos_iff.2 ⟨_, List.mem_ofFn.2 ⟨t, rfl⟩, by simpa using ht⟩
  -- bad elements
  set B := S.filter (fun i => ¬ Two p P' i)
  have hbad : ∀ i ∈ B, 2 ≤ c ∧ Q.countP (fun v => decide (InflW p i v)) = 0 := by
    intro i hi
    simp only [B, Finset.mem_filter] at hi
    obtain ⟨hiS, hnot⟩ := hi
    have hold := hS i hiS
    unfold Two at hold hnot
    rw [hcnt] at hold
    rw [hcnt'] at hnot
    by_cases hc : c = 0
    · simp only [hc, if_true, zero_mul, Nat.add_zero] at hold hnot; omega
    · simp only [hc, if_false] at hnot
      by_cases hL : InflW pp i L
      · have := hAcnt i hL
        simp only [hL, if_true, mul_one] at hold
        omega
      · simp only [hL, if_false, mul_zero, Nat.add_zero] at hold; omega
  have hB1 : B.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro i hi j hj
    by_contra hij
    have hiS : i ∈ S := (Finset.mem_filter.1 hi).1
    have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
    obtain ⟨-, hqi⟩ := hbad i hi
    obtain ⟨-, hqj⟩ := hbad j hj
    have ni : ∀ v ∈ Q, ¬ InflW p i v := fun v hv h =>
      (List.countP_eq_zero.1 hqi) v hv (by simpa using h)
    have nj : ∀ v ∈ Q, ¬ InflW p j v := fun v hv h =>
      (List.countP_eq_zero.1 hqj) v hv (by simpa using h)
    -- tuples are determined by the value of the last gate
    have det : ∀ a b, Off2 i j a b → pp.trace B2 a L = pp.trace B2 b L → tup pp P a = tup pp P b := by
      intro a b hab hL
      rw [tup_eq_iff]
      intro u hu
      rcases hd : down u with _ | v
      · rw [down_eq_none hd]; exact hL
      · have hu' := down_eq_some hd
        subst hu'
        have hvQ : v ∈ Q := List.mem_filterMap.2 ⟨_, hu, hd⟩
        rw [trace_castSucc, trace_castSucc]
        exact noInfl2 (ni v hvQ) (nj v hvQ) hab
    obtain ⟨x, y, z, hxy, hxz, a, b, d⟩ := h3 i hiS j hjS hij
    have hyz : Off2 i j y z := fun q hqi hqj => (hxy q hqi hqj).symm.trans (hxz q hqi hqj)
    have collide : ∀ p q r : Bool, p = q ∨ p = r ∨ q = r := by decide
    rcases collide (pp.trace B2 x L) (pp.trace B2 y L) (pp.trace B2 z L) with e | e | e
    · exact a (det x y hxy e)
    · exact b (det x z hxz e)
    · exact d (det y z hyz e)
  have hBc : B.Nonempty → 2 ≤ c := fun ⟨i, hi⟩ => (hbad i hi).1
  -- induction hypothesis on S \ B
  have hsub : S \ B ⊆ E := fun i hi => hSE (Finset.mem_sdiff.1 hi).1
  have hIH := ih P' E (S \ B) hsub hEss
    (fun i hi => by
      obtain ⟨hiS, hiB⟩ := Finset.mem_sdiff.1 hi
      by_contra hn
      exact hiB (Finset.mem_filter.2 ⟨hiS, hn⟩))
    (fun i hi j hj hij => hThree i j (h3 i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1 hij))
  have hcard : (S \ B).card + B.card = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  by_cases hc : c = 0
  · have hB0 : B.card = 0 := by
      by_contra hne
      have := hBc (Finset.card_pos.1 (by omega))
      omega
    simp only [hc, if_true] at hlen'
    omega
  · simp only [hc, if_false] at hlen'
    by_cases hb : B.card = 0
    · omega
    · have := hBc (Finset.card_pos.1 (by omega))
      omega

/-- **The first-branching bound.** `|E| + |S| ≤ size + |P|`. -/
theorem branch_bound : ∀ {g : ℕ} (p : Program Sig2 n g) (P : List (Wire n g))
    (E S : Finset (Fin n)), S ⊆ E → (∀ i ∈ E, Ess p P i) → (∀ i ∈ S, Two p P i) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Three p P i j) → E.card + S.card ≤ g + P.length := by
  intro g p
  induction p with
  | empty => exact fun P E S hSE hE hS _ => base_bound P E S hSE hE hS
  | gate p line ih => exact fun P E S hSE hE hS h3 => step_bound p line ih P E S hSE hE hS h3

/-! ### Two comparisons on a shared key -/

theorem tup_outputs {m r : ℕ} (C : Circuit Sig2 m r) (x : Fin m → Bool) :
    tup C.program (List.ofFn C.outputs) x = List.ofFn (C.eval B2 x) := by
  simp only [tup, List.map_ofFn]; rfl

theorem tup_outputs_ne {m r : ℕ} (C : Circuit Sig2 m r) {x y : Fin m → Bool}
    (h : C.eval B2 x ≠ C.eval B2 y) :
    tup C.program (List.ofFn C.outputs) x ≠ tup C.program (List.ofFn C.outputs) y := by
  rw [tup_outputs, tup_outputs]
  exact fun e => h (List.ofFn_injective e)

/-- **`TwoCmpNoShareOpen 0` (proved).** Any `B₂` circuit with outputs `[a ≤ b]` and `[b ≤ c]` has at
least `4w - 2 = 2 (2w - 1)` gates: no overlap against the proved single bound `2w - 1`. -/
theorem twoCmpNoShare_zero : TwoCmpNoShareOpen 0 := by
  intro w C hC
  let P := List.ofFn C.outputs
  let S : Finset (Fin (3 * w)) := Finset.univ.image fun j : Fin w => pos (1 : Fin 3) j
  have hSc : S.card = w := by
    rw [Finset.card_image_of_injective _ (fun a b h => (pos_injective h).2)]; simp
  have hEss : ∀ i ∈ (Finset.univ : Finset (Fin (3 * w))), Ess C.program P i := by
    intro i _
    obtain ⟨x, y, hxy, hne⟩ := twoCmp_essential hC i
    exact ⟨x, y, hxy, tup_outputs_ne C hne⟩
  have hTwo : ∀ i ∈ S, Two C.program P i := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    let P0 : Fin 3 → Bool := fun t => decide (t = 0)
    let P1 : Fin 3 → Bool := fun t => decide (t ≠ 2)
    have hoff : Off1 (pos (1 : Fin 3) j) (unitKeys P0 j) (unitKeys P1 j) := by
      intro k hk
      obtain ⟨t, j', rfl⟩ := pos_surjective k
      simp only [unitKeys, ofKeys_pos]
      by_cases ht : t = 1
      · subst ht
        have : j' ≠ j := fun e => hk (by rw [e])
        simp [this]
      · have : P0 t = P1 t := by
          have h3 : ∀ t : Fin 3, t ≠ 1 → P0 t = P1 t := by decide
          exact h3 t ht
        rw [this]
    have hx0 : C.eval B2 (unitKeys P0 j) 0 = false := by
      rw [(hC _).1]; exact le3_unit_pos _ j 0 1 (by decide) (by decide)
    have hy0 : C.eval B2 (unitKeys P1 j) 0 = true := by
      rw [(hC _).1]; exact le3_unit_eq _ j 0 1 (by decide)
    have hx1 : C.eval B2 (unitKeys P0 j) 1 = true := by
      rw [(hC _).2]; exact le3_unit_eq _ j 1 2 (by decide)
    have hy1 : C.eval B2 (unitKeys P1 j) 1 = false := by
      rw [(hC _).2]; exact le3_unit_pos _ j 1 2 (by decide) (by decide)
    have i0 : InflW C.program (pos (1 : Fin 3) j) (C.outputs 0) :=
      ⟨_, _, hoff, by show C.eval B2 _ 0 ≠ C.eval B2 _ 0; rw [hx0, hy0]; decide⟩
    have i1 : InflW C.program (pos (1 : Fin 3) j) (C.outputs 1) :=
      ⟨_, _, hoff, by show C.eval B2 _ 1 ≠ C.eval B2 _ 1; rw [hx1, hy1]; decide⟩
    show 2 ≤ (List.ofFn C.outputs).countP _
    simp [List.ofFn_succ, List.countP_cons, i0, i1]
  have hThree : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Three C.program P i j := by
    intro i hi j hj hij
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    have hab : a ≠ b := fun e => hij (by rw [e])
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨x, y, z, hf, h1, h2, h3⟩ := twoCmp_middle_three hC h
      exact ⟨x, y, z, fun q qa qb => (hf q qa qb).1, fun q qa qb => (hf q qa qb).2,
        tup_outputs_ne C h1, tup_outputs_ne C h2, tup_outputs_ne C h3⟩
    · obtain ⟨x, y, z, hf, h1, h2, h3⟩ := twoCmp_middle_three hC h
      exact ⟨x, y, z, fun q qa qb => (hf q qb qa).1, fun q qa qb => (hf q qb qa).2,
        tup_outputs_ne C h1, tup_outputs_ne C h2, tup_outputs_ne C h3⟩
  have hb := branch_bound C.program P Finset.univ S (Finset.subset_univ _) hEss hTwo hThree
  simp only [Finset.card_univ, Fintype.card_fin, hSc, P, List.length_ofFn] at hb
  show 2 * (2 * w - 1) - 0 ≤ C.size
  omega

end SortVsCheck.JobCosts
