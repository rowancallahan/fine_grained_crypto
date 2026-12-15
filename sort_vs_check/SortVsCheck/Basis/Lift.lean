module

public import SortVsCheck.Nand.Transfer

/-!
# A lifting layer between gate bases

A `Basis` bundles a signature, an interpretation over `Bool`, and a *gadget table*: a uniform
cost `c` such that every binary Boolean function (hence every `B2` gate, constants included)
of two available functions is synthesized with at most `c` gates of the basis.

* `Basis.size_transfer`: a `B2` circuit on `N ≥ 1` inputs has an equivalent `β`-circuit of size
  `≤ c * size`.
* `Basis.embed_b2`: if every `β`-gate has arity `≤ 2`, a `β`-circuit has an equivalent `B2`
  circuit of size `≤ size`.
* `StrictSeparationIn β n w` and the wrappers `sorter_lower_transfer`, `checker_upper_transfer`.
-/

@[expose] public section

namespace SortVsCheck.GateBasis
open Cslib.Circuits SortVsCheck

/-- A gate basis over `Bool` with a gadget table of uniform cost `c`:
any binary Boolean function of two available functions costs at most `c` gates. -/
structure Basis where
  sig : Signature.{0}
  I : Interpretation sig Bool
  c : ℕ
  bin : ∀ {N : ℕ} {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool},
    a ∈ S → b ∈ S → ∀ op : Bool → Bool → Bool,
      Synthesis I S {fun x => op (a x) (b x)} c

namespace Basis
variable (β : Basis)

/-- A constant costs at most `c` gates given any available function. -/
theorem const {N : ℕ} {S : Set ((Fin N → Bool) → Bool)} {a : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (v : Bool) : Synthesis β.I S {fun _ => v} β.c :=
  β.bin ha ha (fun _ _ => v)

theorem prog_synth {N g : ℕ} (hN : 0 < N) (p : Program (fullSignature 2 Bool) N g) :
    Synthesis β.I (inputs N) (Set.range (p.wireFunction B2)) (β.c * g) := by
  induction p with
  | empty =>
    refine Synthesis.of_subset ?_
    rintro _ ⟨w, rfl⟩
    cases w with
    | input i => exact ⟨i, rfl⟩
    | gate j => exact j.elim0
  | @gate g q line ih =>
    have hin : (fun x : Fin N → Bool => x ⟨0, hN⟩) ∈ inputs N ∪ Set.range (q.wireFunction B2) :=
      Or.inl ⟨⟨0, hN⟩, rfl⟩
    have hstep : Synthesis β.I (inputs N ∪ Set.range (q.wireFunction B2))
        {(q.gate line).wireFunction B2 (Wire.gate (Fin.last g))} β.c := by
      obtain ⟨op, wires⟩ := line
      cases op with
      | con c =>
        convert β.const hin c using 2
        funext x
        simp only [Program.wireFunction_gate, Program.gateFunction_gate_last, Line.eval]
        rfl
      | fn f =>
        have ha : q.wireFunction B2 (wires ⟨0, by simp [fullSignature]⟩) ∈
            inputs N ∪ Set.range (q.wireFunction B2) := Or.inr ⟨_, rfl⟩
        have hb : q.wireFunction B2 (wires ⟨1, by simp [fullSignature]⟩) ∈
            inputs N ∪ Set.range (q.wireFunction B2) := Or.inr ⟨_, rfl⟩
        have := β.bin ha hb (fun p q => f ![p, q])
        convert this using 2
        funext x
        simp only [Program.wireFunction_gate, Program.gateFunction_gate_last, Line.eval]
        show f _ = f _
        congr 1
        funext i
        fin_cases i <;> rfl
    refine (ih.comp hstep).mono subset_rfl ?_ (le_of_eq (by ring))
    · rintro _ ⟨w, rfl⟩
      cases w with
      | input i => exact Or.inl ⟨Wire.input i, rfl⟩
      | gate j =>
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact Or.inr rfl
        · exact Or.inl ⟨Wire.gate k, by
            simp only [Program.wireFunction_gate, Program.gateFunction_gate_castSucc]⟩

/-- **Size transfer `B2 → β`.** Every `B2` circuit on `N ≥ 1` inputs has an equivalent
`β`-circuit with at most `β.c * size` gates. -/
theorem size_transfer {N m : ℕ} (hN : 0 < N) (c : Circuit (fullSignature 2 Bool) N m) :
    ∃ d : Circuit β.sig N m, d.eval β.I = c.eval B2 ∧ d.size ≤ β.c * c.size := by
  have h := (β.prog_synth hN c.program).mono (s' := inputs N)
    (t' := Set.range fun j : Fin m => c.program.wireFunction B2 (c.outputs j)) subset_rfl
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) le_rfl
  obtain ⟨d, hd, hs⟩ := h.exists_circuit_outputs
  exact ⟨d, funext fun x => (hd x).trans rfl, hs⟩

/-- **Embedding `β → B2`.** If every `β`-gate has arity `≤ 2`, a `β`-circuit has an equivalent
`B2` circuit that is no larger. -/
theorem embed_b2 (h : ∀ op, β.sig.Arity op ≤ 2) {N m : ℕ} (c : Circuit β.sig N m) :
    ∃ d : Circuit (fullSignature 2 Bool) N m, d.eval B2 = c.eval β.I ∧ d.size ≤ c.size := by
  obtain ⟨d, hd, hs⟩ := c.exists_simulation_le (J := B2) (b := 1)
    (fullInterpretation_simulatesWithCost β.I h)
  exact ⟨d, hd, by simpa using hs⟩

end Basis

/-! ### The `B2` and NAND bases -/

/-- The full binary basis, cost `1`. -/
def b2 : Basis where
  sig := fullSignature 2 Bool
  I := B2
  c := 1
  bin {N S a b} ha hb op := by
    simpa using Synthesis.full_binary (Synthesis.of_mem ha) (Synthesis.of_mem hb) op

/-- NAND, cost `5` (`Nand.bin_gadget`). -/
def nand : Basis where
  sig := Nand.nandSig
  I := Nand.nandI
  c := 5
  bin ha hb op := Nand.bin_gadget ha hb op

/-! ### Strict separation in a basis -/

/-- Strict separation of checking from sorting over the basis `β`. -/
def StrictSeparationIn (β : Basis) (n w : ℕ) : Prop :=
  ∃ K : Circuit β.sig (n * w) 1, ChecksSorted β.I K ∧
    ∀ S : Circuit β.sig (n * w) (n * w), Sorts β.I S → K.size < S.size

theorem strictSeparationIn_b2 (n w : ℕ) : StrictSeparationIn b2 n w ↔ StrictSeparation n w :=
  Iff.rfl

theorem strictSeparationIn_nand (n w : ℕ) :
    StrictSeparationIn nand n w ↔ Nand.StrictSeparationNand n w := Iff.rfl

theorem strictSeparationIn_of_bounds (β : Basis) {n w U : ℕ}
    (hK : ∃ K : Circuit β.sig (n * w) 1, ChecksSorted β.I K ∧ K.size ≤ U)
    (hS : ∀ S : Circuit β.sig (n * w) (n * w), Sorts β.I S → U < S.size) :
    StrictSeparationIn β n w := by
  obtain ⟨K, hK, hs⟩ := hK
  exact ⟨K, hK, fun S h => lt_of_le_of_lt hs (hS S h)⟩

/-! ### Transfer wrappers -/

/-- A `B2` sorter lower bound `L` is a `β` sorter lower bound `L`, when `β` embeds in `B2`. -/
theorem sorter_lower_transfer (β : Basis) (h : ∀ op, β.sig.Arity op ≤ 2) {n w L : ℕ}
    (hL : ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S → L ≤ S.size)
    (S : Circuit β.sig (n * w) (n * w)) (hS : Sorts β.I S) : L ≤ S.size := by
  obtain ⟨d, hd, hs⟩ := β.embed_b2 h S
  exact (hL d fun x => by simpa only [hd] using hS x).trans hs

/-- A `β` sorter lower bound `L` gives, for `B2` sorters, `L ≤ c * size`. -/
theorem sorter_lower_transfer_back (β : Basis) {n w L : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hL : ∀ S : Circuit β.sig (n * w) (n * w), Sorts β.I S → L ≤ S.size)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hS : Sorts B2 S) :
    L ≤ β.c * S.size := by
  obtain ⟨d, hd, hs⟩ := β.size_transfer (Nat.mul_pos hn hw) S
  exact (hL d fun x => by simpa only [hd] using hS x).trans hs

/-- A `B2` checker of size `≤ U` gives a `β` checker of size `≤ c * U`. -/
theorem checker_upper_transfer (β : Basis) {n w U : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (h : ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧ K.size ≤ U) :
    ∃ K : Circuit β.sig (n * w) 1, ChecksSorted β.I K ∧ K.size ≤ β.c * U := by
  obtain ⟨K, hK, hs⟩ := h
  obtain ⟨d, hd, hs'⟩ := β.size_transfer (Nat.mul_pos hn hw) K
  exact ⟨d, fun x => by simpa only [hd] using hK x, hs'.trans (Nat.mul_le_mul_left _ hs)⟩

/-- A `β` checker of size `≤ U` gives a `B2` checker of size `≤ U`, when `β` embeds in `B2`. -/
theorem checker_upper_transfer_back (β : Basis) (h : ∀ op, β.sig.Arity op ≤ 2) {n w U : ℕ}
    (hK : ∃ K : Circuit β.sig (n * w) 1, ChecksSorted β.I K ∧ K.size ≤ U) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧ K.size ≤ U := by
  obtain ⟨K, hK, hs⟩ := hK
  obtain ⟨d, hd, hs'⟩ := β.embed_b2 h K
  exact ⟨d, fun x => by simpa only [hd] using hK x, hs'.trans hs⟩

end SortVsCheck.GateBasis
