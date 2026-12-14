module

public import SortVsCheck.Machine.Defs

/-!
# Unrolling a machine program into a B₂ circuit

`stepCircuit A ins` = (old memory ‖ opcode circuit on the `k` touched cells), then free wiring
by `route`. Its size is the opcode circuit's size. `unroll A P` composes the step circuits.

* `unroll_eval`: the circuit computes `run A P`.
* `unroll_size`: size = sum of the opcode circuit sizes along `P`.
* `unroll_size_le`: size ≤ `P.length * c` when every opcode circuit has ≤ `c` gates.
-/

@[expose] public section

namespace SortVsCheck.Machine

open Cslib.Circuits

variable {k m : ℕ}

/-- The circuit for one step. -/
def stepCircuit (A : ISA k) (ins : Instr A m) : Circuit (fullSignature 2 Bool) m m :=
  (Circuit.wiring _ (route ins.2)).comp
    ((Circuit.id _ m).append ((A.circ ins.1).comp (Circuit.wiring _ ins.2)))

/-- The unrolled circuit of a program. -/
def unroll (A : ISA k) : List (Instr A m) → Circuit (fullSignature 2 Bool) m m
  | [] => Circuit.id _ m
  | ins :: P => (unroll A P).comp (stepCircuit A ins)

theorem stepCircuit_eval (A : ISA k) (ins : Instr A m) (x : Fin m → Bool) :
    (stepCircuit A ins).eval B2 x = step A ins x := by
  funext p
  simp only [stepCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.wiring_computes _ _ _,
    step]
  rw [(A.circ_ok ins.1) _]
  rfl

theorem stepCircuit_size (A : ISA k) (ins : Instr A m) :
    (stepCircuit A ins).size = (A.circ ins.1).size := by
  simp [stepCircuit]

/-- **Correctness of unrolling.** -/
theorem unroll_eval (A : ISA k) (P : List (Instr A m)) (x : Fin m → Bool) :
    (unroll A P).eval B2 x = run A P x := by
  induction P generalizing x with
  | nil => exact (Circuit.wiring_computes _ _) x
  | cons ins P ih => simp only [unroll, Circuit.eval_comp, stepCircuit_eval, ih, run_cons]

/-- **Size of unrolling**: the sum of the opcode circuit sizes. -/
theorem unroll_size (A : ISA k) (P : List (Instr A m)) :
    (unroll A P).size = (P.map fun ins => (A.circ ins.1).size).sum := by
  induction P with
  | nil => rfl
  | cons ins P ih => simp [unroll, stepCircuit_size, ih]

/-- **Size bound**: steps × (largest opcode circuit). -/
theorem unroll_size_le (A : ISA k) (c : ℕ) (hc : ∀ o, (A.circ o).size ≤ c)
    (P : List (Instr A m)) : (unroll A P).size ≤ P.length * c := by
  rw [unroll_size]
  induction P with
  | nil => simp
  | cons ins P ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := hc ins.1
    omega

end SortVsCheck.Machine
