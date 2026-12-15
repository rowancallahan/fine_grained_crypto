module

public import SortVsCheck.PhiLayerOut

/-!
# SIDE MODEL: AND-count (XOR / XNOR / NOT / constants are free)

This file is a **side model** and not the main statement (which counts all `B₂` gates).

A binary operation is *AND-type* if it is not affine over `GF(2)`: not constant, not `±p`, not
`±q`, not `±(p ⊕ q)`.  These are exactly the 8 operations with an odd number of ones in the truth
table (`isAndType_card`).  `andSize C` counts the AND-type gates of a `B₂` circuit.

Main results:

* `andSize_le_size`: `andSize C ≤ C.size`.
* `dm_gateSet_le_andSize`: the rank lemma `dm (gateSet C) ≤ andSize C`; affine gates add nothing
  to `span (1, inputs, gates)`, an AND-type gate adds at most one dimension.
* `sorts_andSize_ge`: every `B₂` circuit sorting `n` keys of `w` bits has `(n - 1) * w ≤ andSize C`
  (from `dBound_layers`).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-- A binary operation is affine over `GF(2)`: `op x y = a·x ⊕ b·y ⊕ c`. -/
def IsAffine2 (op : Bool → Bool → Bool) : Prop :=
  ∃ a b c : Bool, ∀ x y, op x y = xor (xor (a && x) (b && y)) c

/-- **SIDE MODEL (AND-count).** AND-type operation: not affine (not constant, not `±p`, `±q`,
`±(p ⊕ q)`); these are the 8 operations with an odd number of ones in the truth table. -/
def IsAndType (op : Bool → Bool → Bool) : Prop := ¬ IsAffine2 op

/-- Number of tableOnes in the truth table. -/
def tableOnes (op : Bool → Bool → Bool) : ℕ :=
  (op false false).toNat + (op false true).toNat + (op true false).toNat + (op true true).toNat

theorem isAndType_iff_odd (op : Bool → Bool → Bool) : IsAndType op ↔ Odd (tableOnes op) := by
  unfold IsAndType IsAffine2 tableOnes
  revert op
  decide +revert

theorem isAndType_card : (Finset.univ.filter fun op : Bool → Bool → Bool => IsAndType op).card = 8 := by
  have : (Finset.univ.filter fun op : Bool → Bool → Bool => IsAndType op) =
      Finset.univ.filter fun op : Bool → Bool → Bool => Odd (tableOnes op) := by
    ext op; simp [isAndType_iff_odd]
  rw [this]
  decide +revert

/-- The binary operation computed by a gate symbol (constants ignore both arguments). -/
def opBin (op : (fullSignature 2 Bool).Op) : Bool → Bool → Bool :=
  fun a b => fullInterpretation op (fun i => if i.val = 0 then a else b)

/-- Number of AND-type gates of a `B₂` program. -/
noncomputable def andCount : ∀ {n g : ℕ}, Program (fullSignature 2 Bool) n g → ℕ
  | _, _, .empty => 0
  | _, _, .gate p line => andCount p + if IsAndType (opBin line.op) then 1 else 0

/-- **SIDE MODEL (AND-count).** The number of gates of `C` whose operation is AND-type. -/
noncomputable def andSize {m k : ℕ} (C : Circuit (fullSignature 2 Bool) m k) : ℕ :=
  andCount C.program

theorem andCount_le {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) : andCount p ≤ g := by
  induction p with
  | empty => simp [andCount]
  | gate p line ih =>
    simp only [andCount]
    split_ifs <;> omega

theorem andSize_le_size {m k : ℕ} (C : Circuit (fullSignature 2 Bool) m k) :
    andSize C ≤ C.size := andCount_le C.program

/-! ### The rank lemma -/

theorem zv_affine {m : ℕ} (op : Bool → Bool → Bool) (h : IsAffine2 op) (u v : BF m) :
    zv (fun x => op (u x) (v x)) ∈
      Submodule.span (ZMod 2) {zv u, zv v, (1 : PV m)} := by
  obtain ⟨a, b, c, h⟩ := h
  have e : zv (fun x => op (u x) (v x)) =
      (if a then zv u else 0) + (if b then zv v else 0) + (if c then 1 else 0) := by
    funext x
    simp only [zv, h, Pi.add_apply]
    cases a <;> cases b <;> cases c <;> cases hu : u x <;> cases hv : v x <;>
      simp [zv, hu, hv] <;> decide
  rw [e]
  refine add_mem (add_mem ?_ ?_) ?_
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact zero_mem _
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact zero_mem _
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact zero_mem _

theorem dsp_insert_le {m : ℕ} (f : BF m) (S : Finset (BF m)) :
    dsp (insert f S) ≤ dsp S ⊔ Submodule.span (ZMod 2) {zv f} := by
  unfold dsp
  rw [Submodule.span_le]
  rintro v (hv | ⟨g, hg, rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl hv))
  · rcases Finset.mem_insert.1 hg with rfl | hg
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨g, hg, rfl⟩))

theorem finrank_dsp_insert_le {m : ℕ} (f : BF m) (S : Finset (BF m)) :
    Module.finrank (ZMod 2) (dsp (insert f S)) ≤ Module.finrank (ZMod 2) (dsp S) + 1 := by
  refine (Submodule.finrank_mono (dsp_insert_le f S)).trans ?_
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (K := ZMod 2) (V := PV m) (dsp S)
    (Submodule.span (ZMod 2) {zv f})
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {zv f}) ≤ 1 :=
    by simpa using finrank_span_le_card (R := ZMod 2) ({zv f} : Set (PV m))
  omega

/-- The last gate of a `B₂` program is a binary operation of two earlier wires. -/
theorem gate_last_form {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (line : Line (fullSignature 2 Bool) n g) :
    ∃ u v : BF n, IsWire (gateSet p B2) u ∧ IsWire (gateSet p B2) v ∧
      (p.gate line).gateFunction B2 (Fin.last g) = fun x => opBin line.op (u x) (v x) := by
  have ha : (fullSignature 2 Bool).Arity line.op ≤ 2 := (fanInAtMost_two_full (p.gate line)).2
  let u : BF n := if h : 0 < (fullSignature 2 Bool).Arity line.op
    then p.wireFunction B2 (line.wires ⟨0, h⟩) else fun _ => false
  let v : BF n := if h : 1 < (fullSignature 2 Bool).Arity line.op
    then p.wireFunction B2 (line.wires ⟨1, h⟩) else fun _ => false
  have hu : IsWire (gateSet p B2) u := by
    by_cases h : 0 < (fullSignature 2 Bool).Arity line.op
    · simp only [u, h, ↓reduceDIte]; exact isWire_wireFunction p B2 _
    · simp only [u, h, ↓reduceDIte]; exact Or.inl (Or.inl ⟨false, rfl⟩)
  have hv : IsWire (gateSet p B2) v := by
    by_cases h : 1 < (fullSignature 2 Bool).Arity line.op
    · simp only [v, h, ↓reduceDIte]; exact isWire_wireFunction p B2 _
    · simp only [v, h, ↓reduceDIte]; exact Or.inl (Or.inl ⟨false, rfl⟩)
  refine ⟨u, v, hu, hv, ?_⟩
  rw [Program.gateFunction_gate_last]
  funext x
  unfold Line.eval opBin
  congr 1
  funext i
  by_cases h0 : i.val = 0
  · have hpos : 0 < (fullSignature 2 Bool).Arity line.op := by have := i.isLt; omega
    have hi : i = ⟨0, hpos⟩ := Fin.ext h0
    simp only [u, hpos, hi, ↓reduceDIte, ↓reduceIte]
    rfl
  · have h1 : i.val = 1 := by have := i.isLt; omega
    have hpos : 1 < (fullSignature 2 Bool).Arity line.op := by have := i.isLt; omega
    have hi : i = ⟨1, hpos⟩ := Fin.ext h1
    simp only [v, hpos, hi, ↓reduceDIte]
    rfl

/-- **Rank lemma (SIDE MODEL, AND-count).** `dim span (1, inputs, gates) - (m + 1)` is at most the
number of AND-type gates. -/
theorem dm_gateSet_le_andCount {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    dm (gateSet p B2) ≤ andCount p := by
  induction p with
  | empty =>
    have e0 : gateSet (Program.empty : Program (fullSignature 2 Bool) n 0) B2 = ∅ := by
      ext; simp [gateSet]
    have h : dsp (∅ : Finset (BF n)) = baseSp n := by
      unfold dsp baseSp; simp
    unfold dm
    rw [e0, h, finrank_baseSp]; simp [andCount]
  | gate p line ih =>
    obtain ⟨u, v, hu, hv, e⟩ := gate_last_form p line
    have hg : gateSet (p.gate line) B2 =
        insert (fun x => opBin line.op (u x) (v x)) (gateSet p B2) := by
      rw [gateSet_gate, e]
    simp only [andCount]
    rw [hg]
    by_cases hA : IsAndType (opBin line.op)
    · simp only [hA, ↓reduceIte]
      have := finrank_dsp_insert_le (fun x => opBin line.op (u x) (v x)) (gateSet p B2)
      unfold dm at ih ⊢
      omega
    · simp only [hA, ↓reduceIte, add_zero]
      have hAff : IsAffine2 (opBin line.op) := by simpa [IsAndType] using hA
      have hmem : zv (fun x => opBin line.op (u x) (v x)) ∈ dsp (gateSet p B2) := by
        refine (Submodule.span_le.2 ?_) (zv_affine _ hAff u v)
        rintro _ (rfl | rfl | rfl)
        · exact zv_mem_dsp_wire hu
        · exact zv_mem_dsp_wire hv
        · exact baseSp_le_dsp _ (one_mem_baseSp n)
      have hle : dsp (insert (fun x => opBin line.op (u x) (v x)) (gateSet p B2)) ≤
          dsp (gateSet p B2) := by
        refine (dsp_insert_le _ _).trans ?_
        exact sup_le le_rfl (Submodule.span_le.2 (by simpa using hmem))
      have := Submodule.finrank_mono hle
      unfold dm at ih ⊢
      omega

theorem dm_gateSet_le_andSize {m k : ℕ} (C : Circuit (fullSignature 2 Bool) m k) :
    dm (gateSet C.program B2) ≤ andSize C := dm_gateSet_le_andCount C.program

/-- **Corollary (SIDE MODEL, AND-count).** Every `B₂` circuit sorting `n` keys of `w` bits has at
least `(n - 1) * w` AND-type gates. -/
theorem sorts_andSize_ge {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) (n * w))
    (hC : Sorts B2 C) : (n - 1) * w ≤ andSize C := by
  have hb := dBound_layers n w (gateSet C.program B2)
    (C.eval B2) hC
    (sl_gateSet C.program B2 (fanInAtMost_two_full C.program)) (by
      intro p
      have e : (fun z => C.eval B2 z p) = C.program.wireFunction B2 (C.outputs p) := rfl
      rw [e]
      exact isWire_wireFunction _ _ _)
  exact hb.trans (dm_gateSet_le_andSize C)

/-- **OPEN (SIDE MODEL, AND-count): one AND gate beyond the rank bound for two keys.**
Every `B₂` circuit sorting two `w`-bit keys (`w ≥ 2`) has at least `w + 1` AND-type gates.
Data (SAT, `data/andcount/`): true at `w = 2` (exact 3) and `w = 3` (≥ 4); the proved bound
`sorts_andSize_ge` gives only `w`, which equals the AND-count of the constructed checker, so this
`+1` is exactly what an AND-count separation for two keys needs. It cannot give `B₂` separation. -/
def AndPlusOneOpen : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 C →
    w + 1 ≤ andSize C

end SortVsCheck
