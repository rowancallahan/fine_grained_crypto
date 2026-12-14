module

public import SortVsCheck.Machine.Unroll
public import SortVsCheck.Checker
public import SortVsCheck.CheckToSort

/-!
# A 4-cell instruction set for comparing and swapping keys

Every instruction touches 4 cells, read as `(ok, c, a, b)`: two registers (`ok`, carry `c`)
and two key bits `a`, `b`. Opcodes and their B₂ costs:

| opcode | effect                                   | gates |
|--------|------------------------------------------|-------|
| `lsb`  | `c := !a || b`                           | 1     |
| `mid`  | `c := mux a b c` (= if a = b then c else b) | 4  |
| `init` | `ok := c`                                | 0     |
| `acc`  | `ok := ok && c`                          | 1     |
| `swap` | `a := swapLo a b c`, `b := swapHi a b c` | 4     |

Scanning two keys from the least significant bit with `lsb` then `mid` leaves
`c = [key₁ ≤ key₂]` (this is `SortVsCheck.cmp`), and `swap` on every bit then performs the
compare-exchange.
-/

@[expose] public section

namespace SortVsCheck.Machine

open Cslib.Circuits

inductive CmpOp | lsb | mid | init | acc | swap
  deriving DecidableEq, Fintype, Repr

/-- Semantics on `(ok, c, a, b)`. -/
def CmpOp.sem : CmpOp → (Fin 4 → Bool) → Fin 4 → Bool
  | .lsb, y => ![y 0, !y 2 || y 3, y 2, y 3]
  | .mid, y => ![y 0, SortVsCheck.mux (y 2) (y 3) (y 1), y 2, y 3]
  | .init, y => ![y 1, y 1, y 2, y 3]
  | .acc, y => ![y 0 && y 1, y 1, y 2, y 3]
  | .swap, y => ![y 0, y 1, swapLo (y 2) (y 3) (y 1), swapHi (y 2) (y 3) (y 1)]

/-- Gate budget of each opcode. -/
def CmpOp.cost : CmpOp → ℕ
  | .lsb => 1 | .mid => 4 | .init => 0 | .acc => 1 | .swap => 4

private abbrev X (i : Fin 4) : (Fin 4 → Bool) → Bool := fun x => x i

private theorem X_mem (i : Fin 4) : X i ∈ inputs (U := Bool) 4 := ⟨i, rfl⟩

private theorem gate2 {s : Set ((Fin 4 → Bool) → Bool)} {f g : (Fin 4 → Bool) → Bool}
    (hf : f ∈ s) (hg : g ∈ s) (op : Bool → Bool → Bool) :
    Synthesis B2 s {fun x => op (f x) (g x)} 1 := by
  simpa using (Synthesis.of_mem hf).combine (Synthesis.of_mem hg) (b2_gate f g op)

private theorem range4 (f : Fin 4 → (Fin 4 → Bool) → Bool) :
    Set.range f = {f 0, f 1, f 2, f 3} := by
  ext g; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem CmpOp.synth (o : CmpOp) :
    Synthesis B2 (inputs 4) (Set.range fun i x => o.sem x i) o.cost := by
  rw [range4]
  have h0 := X_mem 0; have h1 := X_mem 1; have h2 := X_mem 2; have h3 := X_mem 3
  cases o
  · -- lsb
    refine ((Synthesis.of_subset (s := inputs 4) (t := {X 0, X 2, X 3}) ?_).union
      (gate2 h2 h3 fun a b => !a || b)).mono subset_rfl ?_ le_rfl
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [CmpOp.sem]
  · -- mid: mux a b c = xor b (xnor a b && xor c b)
    have hp := gate2 h2 h3 fun a b => a == b
    have hq := gate2 h1 h3 xor
    have hr := hp.combine hq (b2_gate _ _ and)
    have ho := hr.combine (Synthesis.of_mem h3) (b2_gate _ _ fun u b => xor b u)
    have e : (fun x : Fin 4 → Bool => SortVsCheck.mux (x 2) (x 3) (x 1)) =
        fun x => xor (x 3) ((x 2 == x 3) && xor (x 1) (x 3)) := by
      funext x; cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
    refine ((Synthesis.of_subset (s := inputs 4) (t := {X 0, X 2, X 3}) ?_).union
      ho).mono subset_rfl ?_ le_rfl
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [CmpOp.sem, e]
  · -- init
    refine (Synthesis.of_subset ?_).mono subset_rfl subset_rfl le_rfl
    intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [CmpOp.sem] <;> assumption
  · -- acc
    refine ((Synthesis.of_subset (s := inputs 4) (t := {X 1, X 2, X 3}) ?_).union
      (gate2 h0 h1 and)).mono subset_rfl ?_ le_rfl
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [CmpOp.sem]
  · -- swap: u = xor a b && !c, a' = xor a u, b' = xor b u
    have hu := (gate2 h2 h3 xor).combine (Synthesis.of_mem h1) (b2_gate _ _ fun t c => t && !c)
    have hu' : Synthesis B2 (inputs 4) {fun x => xor (x 2) (x 3) && !x 1} 2 := by simpa using hu
    have hab := (gate2 (s := inputs 4 ∪ {fun x => xor (x 2) (x 3) && !x 1}) (Or.inl h2)
        (Or.inr rfl) xor).union
      (gate2 (s := inputs 4 ∪ {fun x => xor (x 2) (x 3) && !x 1}) (Or.inl h3) (Or.inr rfl) xor)
    refine ((Synthesis.of_subset (s := inputs 4) (t := {X 0, X 1}) ?_).union
      (hu'.trans hab)).mono subset_rfl ?_ le_rfl
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl <;> assumption
    · intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [CmpOp.sem, swapLo, swapHi]

/-- The circuit chosen for each opcode. -/
noncomputable def CmpOp.circ (o : CmpOp) : Circuit (fullSignature 2 Bool) 4 4 :=
  (o.synth.exists_circuit_outputs).choose

theorem CmpOp.circ_ok (o : CmpOp) : (o.circ).Computes B2 o.sem :=
  (o.synth.exists_circuit_outputs).choose_spec.1

theorem CmpOp.circ_size (o : CmpOp) : o.circ.size ≤ o.cost :=
  (o.synth.exists_circuit_outputs).choose_spec.2

/-- The instruction set. -/
noncomputable def cmpISA : ISA 4 where
  Op := CmpOp
  sem := CmpOp.sem
  circ := CmpOp.circ
  circ_ok := CmpOp.circ_ok

end SortVsCheck.Machine
