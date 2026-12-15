module

public import SortVsCheck.Nand.Basis
public import SortVsCheck.Checker

/-!
# SIDE STATEMENT: NAND basis. Transfer between `B2` and NAND circuits

* (a) a NAND circuit is a `B2` circuit of the same size (`B2` size ≤ NAND size);
* (b) a `B2` circuit of size `s` on `N ≥ 1` inputs has a NAND circuit of size `≤ 5 * s`
  (every binary function costs at most 5 NANDs, XNOR being the worst; constants cost 2 or 3
  via an input wire, so no output fix-up is needed);
* (c) consequences for sorter lower bounds and checker upper bounds.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

/-! ### (a) NAND ⊆ B2 -/

theorem exists_b2_of_nand {N m : ℕ} (c : Circuit nandSig N m) :
    ∃ d : Circuit (fullSignature 2 Bool) N m, d.eval B2 = c.eval nandI ∧ d.size ≤ c.size := by
  obtain ⟨d, hd, hs⟩ := c.exists_simulation_le (J := B2) (b := 1)
    (fullInterpretation_simulatesWithCost nandI (fun _ => le_rfl))
  exact ⟨d, hd, by simpa using hs⟩

/-- **(a)** A NAND sorter yields a `B2` sorter that is no larger. -/
theorem sorts_b2_of_nand {n w : ℕ} (S : Circuit nandSig (n * w) (n * w)) (h : Sorts nandI S) :
    ∃ S' : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S' ∧ S'.size ≤ S.size := by
  obtain ⟨d, hd, hs⟩ := exists_b2_of_nand S
  exact ⟨d, fun x => by simpa only [hd] using h x, hs⟩

/-- **(a)** A NAND checker yields a `B2` checker that is no larger. -/
theorem checks_b2_of_nand {n w : ℕ} (K : Circuit nandSig (n * w) 1) (h : ChecksSorted nandI K) :
    ∃ K' : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K' ∧ K'.size ≤ K.size := by
  obtain ⟨d, hd, hs⟩ := exists_b2_of_nand K
  exact ⟨d, fun x => by simpa only [hd] using h x, hs⟩

/-! ### Gate gadgets: straight-line NAND lists -/

section Gadgets

variable {N : ℕ}

/-- Pointwise NAND of two functions. -/
def nd (f g : (Fin N → Bool) → Bool) : (Fin N → Bool) → Bool := fun x => !(f x && g x)

/-- Run a list of NAND gates (pairs of indices into the growing list of values). -/
def run (d : (Fin N → Bool) → Bool) :
    List ((Fin N → Bool) → Bool) → List (ℕ × ℕ) → List ((Fin N → Bool) → Bool)
  | base, [] => base
  | base, ab :: l => run d (base ++ [nd (base.getD ab.1 d) (base.getD ab.2 d)]) l

theorem nand_gate {S : Set ((Fin N → Bool) → Bool)} {f g : (Fin N → Bool) → Bool}
    (hf : f ∈ S) (hg : g ∈ S) : Synthesis nandI S {nd f g} 1 := by
  have := Synthesis.gate (I := nandI) () (fun i => if i.val = 0 then f else g)
    (fun i => by split <;> assumption)
  convert this using 2
  funext x
  simp [nd, nandI]

theorem mem_run_of_mem (d : (Fin N → Bool) → Bool) (l : List (ℕ × ℕ))
    (base : List ((Fin N → Bool) → Bool)) {f} (hf : f ∈ base) : f ∈ run d base l := by
  induction l generalizing base with
  | nil => exact hf
  | cons ab l ih => exact ih _ (by simp [hf])

theorem run_synth (d : (Fin N → Bool) → Bool) (l : List (ℕ × ℕ)) :
    ∀ (base : List ((Fin N → Bool) → Bool)) (S : Set ((Fin N → Bool) → Bool)),
      d ∈ S → (∀ f ∈ base, f ∈ S) → Synthesis nandI S {f | f ∈ run d base l} l.length := by
  induction l with
  | nil =>
    intro base S hd hb
    exact Synthesis.of_subset fun f hf => hb f hf
  | cons ab l ih =>
    intro base S hd hb
    have hget : ∀ i, base.getD i d ∈ S := by
      intro i
      by_cases h : i < base.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hb _ (List.getElem_mem h)
      · have hn : base[i]? = none := List.getElem?_eq_none (by omega)
        simp only [List.getD_eq_getElem?_getD, hn, Option.getD_none]; exact hd
    have h1 := nand_gate (hget ab.1) (hget ab.2)
    have h2 := ih (base ++ [nd (base.getD ab.1 d) (base.getD ab.2 d)])
      (S ∪ {nd (base.getD ab.1 d) (base.getD ab.2 d)}) (Or.inl hd) (by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact Or.inl (hb f h)
        · simp at h; subst h; exact Or.inr rfl)
    have := h1.trans h2
    simpa [run, Nat.add_comm] using this

theorem gad {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (l : List (ℕ × ℕ)) (o : ℕ) (hl : l.length ≤ 5) :
    Synthesis nandI S {(run a [a, b] l).getD o a} 5 := by
  have := run_synth a l [a, b] S ha (by simp [ha, hb])
  refine (this.mono subset_rfl ?_ hl)
  by_cases h : o < (run a [a, b] l).length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    simp only [Set.singleton_subset_iff, Set.mem_ofPred_eq]; exact List.getElem_mem h
  · have hn : (run a [a, b] l)[o]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hn, Option.getD_none]
    exact Set.singleton_subset_iff.mpr (mem_run_of_mem a l [a, b] (by simp))

set_option hygiene false in
macro "gtac" : tactic =>
  `(tactic| (funext x; cases hA : a x <;> cases hB : b x <;> simp [run, nd, hA, hB, *]))

/-- Exact-cost version of `gad`. -/
theorem gadN {S : Set ((Fin N → Bool) → Bool)} {base : List ((Fin N → Bool) → Bool)}
    {d : (Fin N → Bool) → Bool} (hd : d ∈ S) (hdb : d ∈ base) (hb : ∀ f ∈ base, f ∈ S) (l : List (ℕ × ℕ))
    (o : ℕ) : Synthesis nandI S {(run d base l).getD o d} l.length := by
  have := run_synth d l base S hd hb
  refine (this.mono subset_rfl ?_ le_rfl)
  by_cases h : o < (run d base l).length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    simp only [Set.singleton_subset_iff, Set.mem_ofPred_eq]; exact List.getElem_mem h
  · have hn : (run d base l)[o]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hn, Option.getD_none]
    exact Set.singleton_subset_iff.mpr (mem_run_of_mem d l base hdb)

/-- Any binary function of two available functions costs at most 5 NANDs. -/
theorem bin_gadget {S : Set ((Fin N → Bool) → Bool)} {a b : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (op : Bool → Bool → Bool) :
    Synthesis nandI S {fun x => op (a x) (b x)} 5 := by
  have key : ∀ (l : List (ℕ × ℕ)) (o : ℕ), l.length ≤ 5 →
      (fun x => op (a x) (b x)) = (run a [a, b] l).getD o a →
      Synthesis nandI S {fun x => op (a x) (b x)} 5 := by
    intro l o hl e; rw [e]; exact gad ha hb l o hl
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;>
    cases h11 : op true true
  · exact key [(0,0),(0,2),(3,3)] 4 (by decide) (by gtac)
  · exact key [(0,1),(2,2)] 3 (by decide) (by gtac)
  · exact key [(1,1),(0,2),(3,3)] 4 (by decide) (by gtac)
  · exact key [] 0 (by decide) (by gtac)
  · exact key [(0,0),(1,2),(3,3)] 4 (by decide) (by gtac)
  · exact key [] 1 (by decide) (by gtac)
  · exact key [(0,1),(0,2),(1,2),(3,4)] 5 (by decide) (by gtac)
  · exact key [(0,0),(1,1),(2,3)] 4 (by decide) (by gtac)
  · exact key [(0,0),(1,1),(2,3),(4,4)] 5 (by decide) (by gtac)
  · exact key [(0,1),(0,2),(1,2),(3,4),(5,5)] 6 (by decide) (by gtac)
  · exact key [(1,1)] 2 (by decide) (by gtac)
  · exact key [(0,0),(1,2)] 3 (by decide) (by gtac)
  · exact key [(0,0)] 2 (by decide) (by gtac)
  · exact key [(1,1),(0,2)] 3 (by decide) (by gtac)
  · exact key [(0,1)] 2 (by decide) (by gtac)
  · exact key [(0,0),(0,2)] 3 (by decide) (by gtac)

/-- A constant costs at most 3 NANDs given any available function (`T = nand a (nand a a)`,
`F = nand T T`). -/
theorem const_gadget {S : Set ((Fin N → Bool) → Bool)} {a : (Fin N → Bool) → Bool}
    (ha : a ∈ S) (c : Bool) : Synthesis nandI S {fun _ => c} 5 := by
  cases c
  · have := gad ha ha [(0,0),(0,2),(3,3)] 4 (by decide)
    convert this using 2
    funext x; cases hA : a x <;> simp [run, nd, hA]
  · have := gad ha ha [(0,0),(0,2)] 3 (by decide)
    convert this using 2
    funext x; cases hA : a x <;> simp [run, nd, hA]

end Gadgets

/-! ### (b) B2 ⊆ NAND with factor 5 -/

theorem prog_synth {N g : ℕ} (hN : 0 < N) (p : Program (fullSignature 2 Bool) N g) :
    Synthesis nandI (inputs N) (Set.range (p.wireFunction B2)) (5 * g) := by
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
    have hstep : Synthesis nandI (inputs N ∪ Set.range (q.wireFunction B2))
        {(q.gate line).wireFunction B2 (Wire.gate (Fin.last g))} 5 := by
      obtain ⟨op, wires⟩ := line
      cases op with
      | con c =>
        convert const_gadget hin c using 2
        funext x
        simp only [Program.wireFunction_gate, Program.gateFunction_gate_last, Line.eval]
        rfl
      | fn f =>
        have ha : q.wireFunction B2 (wires ⟨0, by simp [fullSignature]⟩) ∈ inputs N ∪ Set.range (q.wireFunction B2) :=
          Or.inr ⟨_, rfl⟩
        have hb : q.wireFunction B2 (wires ⟨1, by simp [fullSignature]⟩) ∈ inputs N ∪ Set.range (q.wireFunction B2) :=
          Or.inr ⟨_, rfl⟩
        have := bin_gadget ha hb (fun p q => f ![p, q])
        convert this using 2
        funext x
        simp only [Program.wireFunction_gate, Program.gateFunction_gate_last, Line.eval]
        show f _ = f _
        congr 1
        funext i
        fin_cases i <;> rfl
    refine (ih.comp hstep).mono subset_rfl ?_ (by omega : 5 * g + 5 ≤ 5 * (g + 1))
    · rintro _ ⟨w, rfl⟩
      cases w with
      | input i => exact Or.inl ⟨Wire.input i, rfl⟩
      | gate j =>
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact Or.inr rfl
        · exact Or.inl ⟨Wire.gate k, by
            simp only [Program.wireFunction_gate, Program.gateFunction_gate_castSucc]⟩

/-- **(b)** Every `B2` circuit on `N ≥ 1` inputs has an equivalent NAND circuit with at most
`5 * size` gates. -/
theorem exists_nand_of_b2 {N m : ℕ} (hN : 0 < N) (c : Circuit (fullSignature 2 Bool) N m) :
    ∃ d : Circuit nandSig N m, d.eval nandI = c.eval B2 ∧ d.size ≤ 5 * c.size := by
  have h := (prog_synth hN c.program).mono (s' := inputs N)
    (t' := Set.range fun j : Fin m => c.program.wireFunction B2 (c.outputs j)) subset_rfl
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) le_rfl
  obtain ⟨d, hd, hs⟩ := h.exists_circuit_outputs
  exact ⟨d, funext fun x => (hd x).trans rfl, hs⟩

/-- **(b)** A `B2` sorter of size `s` gives a NAND sorter of size `≤ 5 s`. -/
theorem sorts_nand_of_b2 {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 S) :
    ∃ S' : Circuit nandSig (n * w) (n * w), Sorts nandI S' ∧ S'.size ≤ 5 * S.size := by
  obtain ⟨d, hd, hs⟩ := exists_nand_of_b2 (Nat.mul_pos hn hw) S
  exact ⟨d, fun x => by simpa only [hd] using h x, hs⟩

/-- **(b)** A `B2` checker of size `s` gives a NAND checker of size `≤ 5 s`. -/
theorem checks_nand_of_b2 {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (K : Circuit (fullSignature 2 Bool) (n * w) 1) (h : ChecksSorted B2 K) :
    ∃ K' : Circuit nandSig (n * w) 1, ChecksSorted nandI K' ∧ K'.size ≤ 5 * K.size := by
  obtain ⟨d, hd, hs⟩ := exists_nand_of_b2 (Nat.mul_pos hn hw) K
  exact ⟨d, fun x => by simpa only [hd] using h x, hs⟩

/-! ### (c) Consequences -/

/-- A NAND sorter lower bound `L` gives a `B2` sorter lower bound `L / 5` (as `L ≤ 5 * size`). -/
theorem b2_sorter_lower_of_nand {n w L : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hL : ∀ S : Circuit nandSig (n * w) (n * w), Sorts nandI S → L ≤ S.size)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hS : Sorts B2 S) : L ≤ 5 * S.size := by
  obtain ⟨S', h', hs⟩ := sorts_nand_of_b2 hn hw S hS
  exact (hL S' h').trans hs

/-- A `B2` sorter lower bound `L` gives a NAND sorter lower bound `L` (no loss). -/
theorem nand_sorter_lower_of_b2 {n w L : ℕ}
    (hL : ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S → L ≤ S.size)
    (S : Circuit nandSig (n * w) (n * w)) (hS : Sorts nandI S) : L ≤ S.size := by
  obtain ⟨S', h', hs⟩ := sorts_b2_of_nand S hS
  exact (hL S' h').trans hs

/-- A `B2` checker upper bound `U` gives a NAND checker upper bound `5 U`. -/
theorem nand_checker_of_b2 {n w U : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (h : ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧ K.size ≤ U) :
    ∃ K : Circuit nandSig (n * w) 1, ChecksSorted nandI K ∧ K.size ≤ 5 * U := by
  obtain ⟨K, hK, hs⟩ := h
  obtain ⟨K', h', hs'⟩ := checks_nand_of_b2 hn hw K hK
  exact ⟨K', h', hs'.trans (Nat.mul_le_mul_left 5 hs)⟩

/-- Generic NAND-checker bound from the `B2` one: `5 ((n-1)(4w-3) + (n-2))`. -/
theorem exists_checker_nand_via_b2 {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ K : Circuit nandSig (n * w) 1, ChecksSorted nandI K ∧
      K.size ≤ 5 * ((n - 1) * (4 * w - 3) + (n - 2)) := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := n) (w := w) hn hw
  exact nand_checker_of_b2 (by omega) hw ⟨K, hK, hs⟩

end SortVsCheck.Nand
