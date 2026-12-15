module

public import SortVsCheck.Basis.Lift

/-!
# Gadget tables: NOR, De Morgan (AND/OR/NOT), AND/XOR/NOT

Generic straight-line machinery `run` (a list of gates `(op, argument wire indices)` over a
growing list of available functions), then, for each basis, the 16 binary functions as explicit
gate lists (found by exhaustive search, checked here by truth table):
NOR cost 5, De Morgan cost 4, `{AND, XOR, NOT}` cost 3.
-/

@[expose] public section

namespace SortVsCheck.GateBasis
open Cslib.Circuits SortVsCheck

section Run
variable {σ : Signature.{0}} (I : Interpretation σ Bool) {N : ℕ}

/-- The gate `op` applied to the wires `l` (indices into `base`, default `d`). -/
def gateFn (op : σ.Op) (l : List ℕ) (base : List ((Fin N → Bool) → Bool))
    (d : (Fin N → Bool) → Bool) : (Fin N → Bool) → Bool :=
  fun x => I op (fun k => (base.getD (l.getD k 0) d) x)

/-- Run a list of gates. -/
def run (d : (Fin N → Bool) → Bool) :
    List ((Fin N → Bool) → Bool) → List (σ.Op × List ℕ) → List ((Fin N → Bool) → Bool)
  | base, [] => base
  | base, (op, l) :: t => run d (base ++ [gateFn I op l base d]) t

theorem mem_run_of_mem (d : (Fin N → Bool) → Bool) (l : List (σ.Op × List ℕ))
    (base : List ((Fin N → Bool) → Bool)) {f} (hf : f ∈ base) : f ∈ run I d base l := by
  induction l generalizing base with
  | nil => exact hf
  | cons ab l ih => exact ih _ (by simp [hf])

theorem run_synth (d : (Fin N → Bool) → Bool) (l : List (σ.Op × List ℕ)) :
    ∀ (base : List ((Fin N → Bool) → Bool)) (S : Set ((Fin N → Bool) → Bool)),
      d ∈ S → (∀ f ∈ base, f ∈ S) → Synthesis I S {f | f ∈ run I d base l} l.length := by
  induction l with
  | nil =>
    intro base S hd hb
    exact Synthesis.of_subset fun f hf => hb f hf
  | cons ab l ih =>
    intro base S hd hb
    obtain ⟨op, wl⟩ := ab
    have hget : ∀ i, base.getD i d ∈ S := by
      intro i
      by_cases h : i < base.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
        exact hb _ (List.getElem_mem h)
      · have hn : base[i]? = none := List.getElem?_eq_none (by omega)
        simp only [List.getD_eq_getElem?_getD, hn, Option.getD_none]; exact hd
    have h1 : Synthesis I S {gateFn I op wl base d} 1 :=
      Synthesis.gate op (fun k => base.getD (wl.getD k 0) d) (fun k => hget _)
    have h2 := ih (base ++ [gateFn I op wl base d]) (S ∪ {gateFn I op wl base d}) (Or.inl hd) (by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact Or.inl (hb f h)
        · simp at h; subst h; exact Or.inr rfl)
    have := h1.trans h2
    simpa [run, Nat.add_comm] using this

/-- A gate list, then read off wire `o`. -/
theorem gad {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (l : List (σ.Op × List ℕ)) (o : ℕ) {c : ℕ} (hl : l.length ≤ c) :
    Synthesis I S {(run I a [a, b] l).getD o a} c := by
  have := run_synth I a l [a, b] S ha (by simp [ha, hb])
  refine (this.mono subset_rfl ?_ hl)
  by_cases h : o < (run I a [a, b] l).length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    simp only [Set.singleton_subset_iff, Set.mem_ofPred_eq]; exact List.getElem_mem h
  · have hn : (run I a [a, b] l)[o]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hn, Option.getD_none]
    exact Set.singleton_subset_iff.mpr (mem_run_of_mem I a l [a, b] (by simp))

end Run

/-! ### Signature of `{AND, XOR, NOT}` -/

inductive XOp where
  | and
  | xor
  | not
  deriving DecidableEq

abbrev xorSig : Signature.{0} where
  Op := XOp
  Arity
    | .and | .xor => 2
    | .not => 1

def xorI : Interpretation xorSig Bool
  | .and, v => v 0 && v 1
  | .xor, v => xor (v 0) (v 1)
  | .not, v => !v 0

set_option hygiene false in
macro "gtac" : tactic =>
  `(tactic| (funext x; cases hA : a x <;> cases hB : b x <;>
    simp [run, gateFn, norI, xorI, Boolean.interpretation, hA, hB, *]))

/-! ### NOR -/

abbrev norSig : Signature.{0} where
  Op := Unit
  Arity _ := 2

abbrev norI : Interpretation norSig Bool := fun _ v => !(v 0 || v 1)

theorem bin_nor {N : ℕ} {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (op : Bool → Bool → Bool) :
    Synthesis norI S {fun x => op (a x) (b x)} 5 := by
  have key : ∀ (l : List (norSig.Op × List ℕ)) (o : ℕ), l.length ≤ 5 →
      (fun x => op (a x) (b x)) = (run norI a [a, b] l).getD o a →
      Synthesis norI S {fun x => op (a x) (b x)} 5 := by
    intro l o hl e; rw [e]; exact gad norI ha hb l o hl
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;>
    cases h11 : op true true
  · exact key [((), [0, 0]), ((), [0, 2])] 3 (by decide) (by gtac)
  · exact key [((), [0, 0]), ((), [1, 1]), ((), [2, 3])] 4 (by decide) (by gtac)
  · exact key [((), [0, 0]), ((), [1, 2])] 3 (by decide) (by gtac)
  · exact key [] 0 (by decide) (by gtac)
  · exact key [((), [0, 1]), ((), [0, 2])] 3 (by decide) (by gtac)
  · exact key [] 1 (by decide) (by gtac)
  · exact key [((), [0, 0]), ((), [0, 1]), ((), [1, 1]), ((), [2, 4]), ((), [3, 5])] 6 (by decide) (by gtac)
  · exact key [((), [0, 1]), ((), [2, 2])] 3 (by decide) (by gtac)
  · exact key [((), [0, 1])] 2 (by decide) (by gtac)
  · exact key [((), [0, 1]), ((), [0, 2]), ((), [1, 2]), ((), [3, 4])] 5 (by decide) (by gtac)
  · exact key [((), [1, 1])] 2 (by decide) (by gtac)
  · exact key [((), [0, 1]), ((), [0, 2]), ((), [3, 3])] 4 (by decide) (by gtac)
  · exact key [((), [0, 0])] 2 (by decide) (by gtac)
  · exact key [((), [0, 0]), ((), [1, 2]), ((), [3, 3])] 4 (by decide) (by gtac)
  · exact key [((), [0, 0]), ((), [1, 1]), ((), [2, 3]), ((), [4, 4])] 5 (by decide) (by gtac)
  · exact key [((), [0, 0]), ((), [0, 2]), ((), [3, 3])] 4 (by decide) (by gtac)

/-- NOR, cost `5`. -/
def nor : Basis where
  sig := norSig
  I := norI
  c := 5
  bin ha hb op := bin_nor ha hb op

/-! ### De Morgan: AND, OR, NOT (and constants) -/

theorem bin_dm {N : ℕ} {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (op : Bool → Bool → Bool) :
    Synthesis DeMorgan S {fun x => op (a x) (b x)} 4 := by
  have key : ∀ (l : List (Boolean.signature.Op × List ℕ)) (o : ℕ), l.length ≤ 4 →
      (fun x => op (a x) (b x)) = (run DeMorgan a [a, b] l).getD o a →
      Synthesis DeMorgan S {fun x => op (a x) (b x)} 4 := by
    intro l o hl e; rw [e]; exact gad DeMorgan ha hb l o hl
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;>
    cases h11 : op true true
  · exact key [(Boolean.Op.not, [0]), (Boolean.Op.and, [0, 2])] 3 (by decide) (by gtac)
  · exact key [(Boolean.Op.and, [0, 1])] 2 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [1]), (Boolean.Op.and, [0, 2])] 3 (by decide) (by gtac)
  · exact key [] 0 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [0]), (Boolean.Op.and, [1, 2])] 3 (by decide) (by gtac)
  · exact key [] 1 (by decide) (by gtac)
  · exact key [(Boolean.Op.and, [0, 1]), (Boolean.Op.or, [0, 1]), (Boolean.Op.not, [2]), (Boolean.Op.and, [3, 4])] 5 (by decide) (by gtac)
  · exact key [(Boolean.Op.or, [0, 1])] 2 (by decide) (by gtac)
  · exact key [(Boolean.Op.or, [0, 1]), (Boolean.Op.not, [2])] 3 (by decide) (by gtac)
  · exact key [(Boolean.Op.and, [0, 1]), (Boolean.Op.or, [0, 1]), (Boolean.Op.not, [3]), (Boolean.Op.or, [2, 4])] 5 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [1])] 2 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [1]), (Boolean.Op.or, [0, 2])] 3 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [0])] 2 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [0]), (Boolean.Op.or, [1, 2])] 3 (by decide) (by gtac)
  · exact key [(Boolean.Op.and, [0, 1]), (Boolean.Op.not, [2])] 3 (by decide) (by gtac)
  · exact key [(Boolean.Op.not, [0]), (Boolean.Op.or, [0, 2])] 3 (by decide) (by gtac)

/-- De Morgan basis (AND, OR, NOT, constants), cost `4`. Mixed arity (0, 1, 2) is handled
by `Synthesis`; constants are synthesized from an available function like any binary
function, though `Boolean.Op.const` would also give them in one gate. -/
def deMorgan : Basis where
  sig := Boolean.signature
  I := DeMorgan
  c := 4
  bin ha hb op := bin_dm ha hb op

/-! ### AND, XOR, NOT -/

theorem bin_xor {N : ℕ} {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (op : Bool → Bool → Bool) :
    Synthesis xorI S {fun x => op (a x) (b x)} 3 := by
  have key : ∀ (l : List (xorSig.Op × List ℕ)) (o : ℕ), l.length ≤ 3 →
      (fun x => op (a x) (b x)) = (run xorI a [a, b] l).getD o a →
      Synthesis xorI S {fun x => op (a x) (b x)} 3 := by
    intro l o hl e; rw [e]; exact gad xorI ha hb l o hl
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;>
    cases h11 : op true true
  · exact key [(XOp.xor, [0, 0])] 2 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1])] 2 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1]), (XOp.xor, [0, 2])] 3 (by decide) (by gtac)
  · exact key [] 0 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1]), (XOp.xor, [1, 2])] 3 (by decide) (by gtac)
  · exact key [] 1 (by decide) (by gtac)
  · exact key [(XOp.xor, [0, 1])] 2 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1]), (XOp.xor, [0, 1]), (XOp.xor, [2, 3])] 4 (by decide) (by gtac)
  · exact key [(XOp.not, [0]), (XOp.and, [1, 2]), (XOp.xor, [2, 3])] 4 (by decide) (by gtac)
  · exact key [(XOp.xor, [0, 1]), (XOp.not, [2])] 3 (by decide) (by gtac)
  · exact key [(XOp.not, [1])] 2 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1]), (XOp.xor, [1, 2]), (XOp.not, [3])] 4 (by decide) (by gtac)
  · exact key [(XOp.not, [0])] 2 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1]), (XOp.xor, [0, 2]), (XOp.not, [3])] 4 (by decide) (by gtac)
  · exact key [(XOp.and, [0, 1]), (XOp.not, [2])] 3 (by decide) (by gtac)
  · exact key [(XOp.xor, [0, 0]), (XOp.not, [2])] 3 (by decide) (by gtac)

/-- `{AND, XOR, NOT}`, cost `3` (no constants in the signature). -/
def andXorNot : Basis where
  sig := xorSig
  I := xorI
  c := 3
  bin ha hb op := bin_xor ha hb op

/-! ### Every gate has arity `≤ 2` -/

theorem arity_b2 : ∀ op, b2.sig.Arity op ≤ 2 := by
  intro op; cases op <;> simp [b2, fullSignature]
theorem arity_nand : ∀ op, nand.sig.Arity op ≤ 2 := fun _ => le_rfl
theorem arity_nor : ∀ op, nor.sig.Arity op ≤ 2 := fun _ => le_rfl
theorem arity_deMorgan : ∀ op, deMorgan.sig.Arity op ≤ 2 := by
  intro op; cases op <;> simp [deMorgan]
theorem arity_andXorNot : ∀ op, andXorNot.sig.Arity op ≤ 2 := by
  intro op; cases op <;> simp [andXorNot]

end SortVsCheck.GateBasis
