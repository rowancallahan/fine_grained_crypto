import SortVsCheck.Distinct
import SortVsCheck.Monotone
import OAIExtMin.DistinctCircuit

/-!
# Discharging `SortVsCheck.DistinctLowerBound`

`toBCirc` translates a CSLib circuit `Circuit (fullSignature 2 Bool) N 1` into the minimal
`B₂` circuit model `OAIExtMin.BCirc` (same size, same value), so that the lower bound
`OAIExtMin.distinct_lower_bound` (ported from the openai/math development, `OAI/`, Apache-2.0,
see `OAI/NOTICE`) yields `SortVsCheck.DistinctLowerBound c η` for some `c, η > 0`, with the
statement of the latter unchanged.  No axioms beyond the standard three are used; `c` and `η`
(and the threshold in `∀ᶠ w`) are existential, hence non-effective.
-/

namespace OAIExtMin
open Cslib.Circuits

/-- Index of a CSLib wire in the flat numbering of `BProg` (inputs first, then gates). -/
def wireIdx {N s : ℕ} : Wire N s → Fin (N + s)
  | .input i => Fin.castAdd s i
  | .gate j => Fin.natAdd N j

/-- Translate one CSLib gate (arity 2 function, or constant). -/
def lineB {N s : ℕ} : (op : (fullSignature 2 Bool).Op) →
    (Fin ((fullSignature 2 Bool).Arity op) → Wire N s) → BLine (N + s)
  | .fn f, ws => .fn (fun a b => f ![a, b]) (wireIdx (ws (0 : Fin 2))) (wireIdx (ws (1 : Fin 2)))
  | .con c, _ => .con c

def progB {N : ℕ} : {s : ℕ} → Program (fullSignature 2 Bool) N s → BProg N s
  | _, .empty => .empty
  | _, .gate p l => .gate (progB p) (lineB l.op l.wires)

theorem lineB_eval {N s : ℕ} (op : (fullSignature 2 Bool).Op)
    (ws : Fin ((fullSignature 2 Bool).Arity op) → Wire N s)
    (v : Fin (N + s) → Bool) (x : Fin N → Bool) (g : Fin s → Bool)
    (hv : ∀ w, v (wireIdx w) = Wire.elim x g w) :
    (lineB op ws).eval v = (fullInterpretation (k := 2) (Carrier := Bool)) op
      (Wire.elim x g ∘ ws) := by
  cases op with
  | con c => rfl
  | fn f =>
    show f ![v (wireIdx (ws (0 : Fin 2))), v (wireIdx (ws (1 : Fin 2)))] = f _
    congr 1
    funext i
    fin_cases i <;> exact hv _

theorem progB_eval {N : ℕ} (x : Fin N → Bool) : ∀ {s : ℕ} (p : Program (fullSignature 2 Bool) N s)
    (w : Wire N s), (progB p).eval x (wireIdx w) = p.trace fullInterpretation x w := by
  intro s p
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | gate p l ih =>
    rename_i s
    intro w
    have hl : (lineB l.op l.wires).eval ((progB p).eval x) =
        l.eval fullInterpretation x (p.eval fullInterpretation x) :=
      lineB_eval l.op l.wires _ x _ (fun w => ih w)
    cases w with
    | input i =>
      have : wireIdx (Wire.input i : Wire N (s + 1)) = Fin.castSucc (wireIdx (Wire.input i)) := by
        simp [wireIdx]; exact Fin.ext rfl
      simp only [progB, BProg.eval, this, Fin.snoc_castSucc]
      simpa using ih (.input i)
    | gate j =>
      cases j using Fin.lastCases with
      | last =>
        have : wireIdx (Wire.gate (Fin.last s) : Wire N (s + 1)) = Fin.last (N + s) := by
          simp [wireIdx]
        simp only [progB, BProg.eval, this, hl]
        simp [Program.trace]
      | cast j =>
        have : wireIdx (Wire.gate j.castSucc : Wire N (s + 1)) = Fin.castSucc (wireIdx (Wire.gate j)) := by
          simp [wireIdx]
        simp only [progB, BProg.eval, this, Fin.snoc_castSucc]
        have := ih (.gate j)
        simpa [Program.trace] using this

/-- Translation of a one-output CSLib `B₂` circuit to `BCirc`: same size, same value. -/
def toBCirc {N : ℕ} (C : Circuit (fullSignature 2 Bool) N 1) : BCirc N where
  size := C.size
  prog := progB C.program
  out := wireIdx (C.outputs 0)

theorem toBCirc_size {N : ℕ} (C : Circuit (fullSignature 2 Bool) N 1) :
    (toBCirc C).size = C.size := rfl

theorem toBCirc_eval {N : ℕ} (C : Circuit (fullSignature 2 Bool) N 1) (x : Fin N → Bool) :
    (toBCirc C).eval x = C.eval SortVsCheck.B2 x 0 :=
  progB_eval x C.program (C.outputs 0)

theorem allDistinct_iff {n w : ℕ} (x : Fin (n * w) → Bool) :
    SortVsCheck.AllDistinct x ↔ AllDistinctE x := Iff.rfl

theorem computesDistinct_toBCirc {w : ℕ}
    (D : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) 1)
    (h : SortVsCheck.ComputesDistinct D) : ComputesDistinct (toBCirc D) := by
  intro x
  rw [toBCirc_eval, h x]
  exact allDistinct_iff x

end OAIExtMin

namespace SortVsCheck.Min
open Cslib.Circuits

/-- **The distinctness lower bound holds.** There exist `c, η > 0` with
`SortVsCheck.DistinctLowerBound c η` (statement unchanged).  Depends on the ported
openai/math development (`OAI/`, Apache-2.0, see `OAI/NOTICE`), not on any axiom; `η` and the
threshold in `∀ᶠ w` are existential (non-effective). -/
theorem distinctLowerBound_holds : ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ DistinctLowerBound c η := by
  obtain ⟨c, η, hc, hη, h⟩ := OAIExtMin.distinct_lower_bound
  refine ⟨c, η, hc, hη, ?_⟩
  filter_upwards [h] with w hw D hD
  have := hw (OAIExtMin.toBCirc D) (OAIExtMin.computesDistinct_toBCirc D hD)
  simpa [OAIExtMin.toBCirc_size] using this

/-- **Unconditional sort/check ratio.** There are `c, η > 0` (in fact only `η` matters; both
existential) such that for every `C' ≥ 0` and all large `w`, there is a `B₂` checker of size
`≤ 4N` (`N = 2w · 2^w`) such that every `B₂` sorter of `2^w` keys of `2w` bits has size at
least `C'` times the checker's.  Depends on the ported openai/math development (`OAI/`,
Apache-2.0, see `OAI/NOTICE`), not on any axiom; `η` and the threshold are existential
(non-effective). -/
theorem sort_check_ratio_unbounded_proved :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ C' : ℝ, 0 ≤ C' →
      ∀ᶠ w in Filter.atTop,
        ∃ K : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) 1,
          ChecksSorted B2 K ∧ (K.size : ℝ) ≤ 4 * ((2 * w) * 2 ^ w : ℝ) ∧
          ∀ S : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) (2 ^ w * (2 * w)),
            Sorts B2 S → C' * K.size ≤ S.size := by
  obtain ⟨c, η, hc, hη, h⟩ := distinctLowerBound_holds
  exact ⟨c, η, hc, hη, fun C' hC' => sort_check_ratio_unbounded hc hη h C' hC'⟩

/-- **Unconditional sorter lower bound.** There are `c, η > 0` such that for all large `w`,
every `B₂` sorter of `n ≥ 2^w` keys of `k ≥ 2w` bits has size at least
`c·N·w^η − 4N`, `N = 2w·2^w`.  Depends on the ported openai/math development (`OAI/`,
Apache-2.0, see `OAI/NOTICE`), not on any axiom; `η` and the threshold are existential
(non-effective). -/
theorem sorter_lower_proved :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ w in Filter.atTop, ∀ n k : ℕ, 2 ^ w ≤ n → 2 * w ≤ k →
      ∀ S : Circuit (fullSignature 2 Bool) (n * k) (n * k), Sorts B2 S →
        c * ((2 * w) * 2 ^ w : ℝ) * (w : ℝ) ^ η - 4 * ((2 * w) * 2 ^ w : ℝ) ≤ S.size := by
  obtain ⟨c, η, hc, hη, h⟩ := distinctLowerBound_holds
  exact ⟨c, η, hc, hη, sorter_lower_of_distinct h⟩

end SortVsCheck.Min
