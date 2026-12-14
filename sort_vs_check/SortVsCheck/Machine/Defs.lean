module

public import SortVsCheck.Defs
public import Cslib.Computability.Circuit.Composition

/-!
# A tiny oblivious "von Neumann" machine

Memory: `m` bits (`Fin m → Bool`). A fixed *instruction set* `A : ISA k` lists opcodes; each
opcode is a local update of `k` bits, given both as a function (`sem`) and as a B₂ circuit
(`circ`) that provably computes it.

An *instruction* is an opcode together with the `k` addresses it reads and writes. A *program*
is a list of instructions, executed in order. Which cells are touched at step `t` is fixed by
the program text, not by the data: the head schedule is **oblivious**.

Why oblivious: then one step is a constant-size circuit (the opcode's circuit plus free wiring),
so unrolling `T` steps costs `∑ (circuit sizes) ≤ T · c`, with no factor of the memory size.
A data-dependent head would need a multiplexer over all `m` cells per step (`Θ(m)` gates).

Registers ("finite control") are just cells that every instruction touches; a classical
`h`-head machine with `s` state bits is the case `k = s + h`.

Write conflicts (two of the `k` addresses equal) are resolved by `route`: the first listed
address wins. Programs below use injective addresses, where this does not arise.
-/

@[expose] public section

namespace SortVsCheck.Machine

open Cslib.Circuits

/-- An instruction set: opcodes acting on `k` bits, each with a B₂ circuit computing it. -/
structure ISA (k : ℕ) where
  Op : Type
  sem : Op → (Fin k → Bool) → Fin k → Bool
  circ : Op → Circuit (fullSignature 2 Bool) k k
  circ_ok : ∀ o, (circ o).Computes B2 (sem o)

variable {k m : ℕ}

/-- An instruction: an opcode and the `k` memory cells it acts on. -/
abbrev Instr (A : ISA k) (m : ℕ) : Type := A.Op × (Fin k → Fin m)

/-- After a step, cell `p` takes update output `i` for the first `i` with `addr i = p`;
otherwise it keeps its old value. Index `castAdd` = old memory, `natAdd` = update output. -/
def route (addr : Fin k → Fin m) (p : Fin m) : Fin (m + k) :=
  (List.finRange k).foldr (fun i acc => if addr i = p then Fin.natAdd m i else acc)
    (Fin.castAdd k p)

/-- One machine step. -/
def step (A : ISA k) (ins : Instr A m) (x : Fin m → Bool) : Fin m → Bool :=
  fun p => Fin.append x (A.sem ins.1 (x ∘ ins.2)) (route ins.2 p)

/-- Run a program. -/
def run (A : ISA k) : List (Instr A m) → (Fin m → Bool) → Fin m → Bool
  | [], x => x
  | ins :: P, x => run A P (step A ins x)

theorem run_nil (A : ISA k) (x : Fin m → Bool) : run A [] x = x := rfl

theorem run_cons (A : ISA k) (ins : Instr A m) (P : List (Instr A m)) (x : Fin m → Bool) :
    run A (ins :: P) x = run A P (step A ins x) := rfl

theorem run_append (A : ISA k) (P Q : List (Instr A m)) (x : Fin m → Bool) :
    run A (P ++ Q) x = run A Q (run A P x) := by
  induction P generalizing x with
  | nil => rfl
  | cons ins P ih => exact ih _

private theorem foldr_ne (addr : Fin k → Fin m) (p : Fin m) (l : List (Fin k))
    (h : ∀ i ∈ l, addr i ≠ p) :
    l.foldr (fun i acc => if addr i = p then Fin.natAdd m i else acc) (Fin.castAdd k p) =
      Fin.castAdd k p := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, if_neg (h j (by simp))]
    exact ih fun i hi => h i (by simp [hi])

private theorem foldr_eq (addr : Fin k → Fin m) (i : Fin k) (l : List (Fin k)) (hi : i ∈ l)
    (h : ∀ j ∈ l, addr j = addr i → j = i) :
    l.foldr (fun j acc => if addr j = addr i then Fin.natAdd m j else acc)
      (Fin.castAdd k (addr i)) = Fin.natAdd m i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.foldr_cons]
    by_cases hj : addr j = addr i
    · rw [if_pos hj, h j (by simp) hj]
    · rw [if_neg hj]
      have hil : i ∈ l := by
        rcases List.mem_cons.mp hi with rfl | h' <;> [exact absurd rfl hj; exact h']
      exact ih hil fun j' hj' => h j' (by simp [hj'])

/-- A cell no address points to is not written. -/
theorem route_of_ne (addr : Fin k → Fin m) (p : Fin m) (h : ∀ i, addr i ≠ p) :
    route addr p = Fin.castAdd k p :=
  foldr_ne addr p _ fun i _ => h i

/-- With injective addresses, cell `addr i` receives update output `i`. -/
theorem route_addr {addr : Fin k → Fin m} (h : Function.Injective addr) (i : Fin k) :
    route addr (addr i) = Fin.natAdd m i :=
  foldr_eq addr i _ (List.mem_finRange i) fun j _ hj => h hj

theorem step_of_ne (A : ISA k) (ins : Instr A m) (x : Fin m → Bool) (p : Fin m)
    (h : ∀ i, ins.2 i ≠ p) : step A ins x p = x p := by
  simp [step, route_of_ne _ _ h]

theorem step_addr (A : ISA k) (ins : Instr A m) (h : Function.Injective ins.2)
    (x : Fin m → Bool) (i : Fin k) : step A ins x (ins.2 i) = A.sem ins.1 (x ∘ ins.2) i := by
  simp [step, route_addr h]

end SortVsCheck.Machine
