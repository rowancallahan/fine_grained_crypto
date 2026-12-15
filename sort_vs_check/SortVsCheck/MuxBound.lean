module

public import SortVsCheck.TwoKey

/-!
# MUX lower bound (warm-up for PLACE)

`MUX(n, w)`: `n` data words of `w` bits (flat layout of `Defs.lean`, bit `j` of word `i` at
`pos i j`) followed by a `b`-bit address `a` (little endian: address bit `k` is `a.testBit k`).
The `w` outputs are the bits of word `a`; the address is shared by all `w` output bits.
`IsMux b C` asks for this on every valid address `a < n`.

Proved here (no `sorry`, no axioms):

* `inputSupport_card_le`: a `B₂` circuit with `o` outputs depends structurally on at most
  `size + o` inputs (fan-in two: a gate-elimination count over the program).
* `mux_reads_data_bit`: every data bit is read (`pos j i` is in the input support).
* `mux_size_add_ge`: `n * w ≤ size + w` (so `size ≥ (n-1) w`).
* `mux_reads_addr_bit`, `mux_size_add_ge_addr`: with `2^k < n` for all `k < b` and `1 ≤ w`
  the address bits are read as well: `n * w + b ≤ size + w`.

**OPEN**: `MuxSharedOpen c n0`, the per-data-bit gate-elimination bound `size ≥ 2 n w - c`.
How it would feed PLACE: fix the advice of `PLACE(n, w)` to the rank pattern in which block `i`
carries rank `r`; then output position `r` is `key i` (a MUX over the `n` keys whose
selector is the advice), so the `n w` output bits of PLACE restricted to a family of advice
patterns are `w`-bit MUXes sharing the (restricted) address.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-! ### Support counting -/

theorem support_card_le {m : ℕ} :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) m g) (W : Finset (Wire m g)),
      (W.biUnion p.wireSupport).card ≤ g + W.card := by
  intro g p
  induction p with
  | empty =>
    intro W
    have h : W.biUnion (Program.empty : Program (fullSignature 2 Bool) m 0).wireSupport ⊆
        W.image (Wire.elim id (fun j : Fin 0 => j.elim0)) := by
      intro u hu
      obtain ⟨w, hw, hu⟩ := Finset.mem_biUnion.1 hu
      cases w with
      | input i => simp at hu; exact Finset.mem_image.2 ⟨_, hw, by simp [hu]⟩
      | gate j => exact j.elim0
    simpa using (Finset.card_le_card h).trans Finset.card_image_le
  | @gate g q line ih =>
    intro W
    classical
    set last : Wire m (g + 1) := Wire.gate (Fin.last g)
    let F : Finset (Wire m g) := Finset.univ.filter fun w => w.castSucc ∈ W
    let A : Finset (Wire m g) := if last ∈ W then Finset.univ.image line.wires else ∅
    have hsub : W.biUnion (q.gate line).wireSupport ⊆ (F ∪ A).biUnion q.wireSupport := by
      intro u hu
      obtain ⟨w, hw, hu⟩ := Finset.mem_biUnion.1 hu
      refine Finset.mem_biUnion.2 ?_
      induction w using Wire.lastCases with
      | last =>
        rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hu
        obtain ⟨arg, harg⟩ := hu
        refine ⟨line.wires arg, Finset.mem_union_right _ ?_, harg⟩
        simp [A, last, hw]
      | castSucc w' =>
        rw [Program.wireSupport_gate_castSucc] at hu
        exact ⟨w', Finset.mem_union_left _ (by simp [F, hw]), hu⟩
    have hF : F.card ≤ (W.erase last).card := by
      refine Finset.card_le_card_of_injOn Wire.castSucc ?_ ?_
      · intro w hw
        simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
        refine ⟨hw, ?_⟩
        cases w <;> simp [last, Wire.castSucc]
      · intro a _ b _ h
        cases a <;> cases b <;> simp_all [Wire.castSucc, Fin.castSucc_inj]
    have hA : A.card ≤ 2 := by
      by_cases hl : last ∈ W
      · simp only [A, hl, ite_true]
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, Fintype.card_fin]
        rcases line with ⟨op, ws⟩
        cases op <;> simp [fullSignature]
      · simp [A, hl]
    have h1 := (Finset.card_le_card hsub).trans (ih (F ∪ A))
    have h2 := Finset.card_union_le F A
    by_cases hl : last ∈ W
    · have h3 : (W.erase last).card + 1 = W.card := Finset.card_erase_add_one hl
      have : A.card ≤ 2 := hA
      omega
    · have h3 : W.erase last = W := Finset.erase_eq_of_notMem hl
      have : A = ∅ := by simp [A, hl]
      rw [this] at h2 h1
      simp only [Finset.union_empty] at h1
      rw [h3] at hF
      omega

theorem inputSupport_card_le {m o : ℕ} (C : Circuit (fullSignature 2 Bool) m o) :
    C.inputSupport.card ≤ C.size + o := by
  classical
  have h : C.inputSupport = (Finset.univ.image C.outputs).biUnion C.program.wireSupport := by
    ext u; simp [Circuit.inputSupport]
  rw [h]
  refine (support_card_le C.program _).trans ?_
  have : (Finset.univ.image C.outputs).card ≤ o := by
    refine Finset.card_image_le.trans ?_; simp
  omega

/-! ### MUX -/

/-- Address bits, little endian. -/
def addrBits (b a : ℕ) : Fin b → Bool := fun k => a.testBit k

/-- The MUX input: flat data followed by the address. -/
def muxInput {n w : ℕ} (b : ℕ) (d : Fin (n * w) → Bool) (a : ℕ) : Fin (n * w + b) → Bool :=
  Fin.append d (addrBits b a)

/-- `C` is a `MUX(n, w)` with `b` address bits: on every valid address it outputs word `a`. -/
def IsMux {n w : ℕ} (b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w + b) w) : Prop :=
  ∀ (d : Fin (n * w) → Bool) (a : Fin n) (j : Fin w),
    C.eval B2 (muxInput b d a) j = d (pos a j)

/-- **Every data bit is read.** -/
theorem mux_reads_data_bit {n w b : ℕ} {C : Circuit (fullSignature 2 Bool) (n * w + b) w}
    (hC : IsMux b C) (a : Fin n) (j : Fin w) :
    Fin.castAdd b (pos a j) ∈ C.inputSupport := by
  classical
  by_contra hn
  let d : Fin (n * w) → Bool := fun _ => false
  let d' : Fin (n * w) → Bool := Function.update d (pos a j) true
  have h1 := hC d a j
  have h2 := hC d' a j
  have hdep := C.dependsOn_eval B2 (x := muxInput b d a) (y := muxInput b d' a)
  have hev : C.eval B2 (muxInput b d a) = C.eval B2 (muxInput b d' a) := by
    refine hdep fun q hq => ?_
    have hq' : q ≠ Fin.castAdd b (pos a j) := fun h => hn (h ▸ hq)
    induction q using Fin.addCases with
    | left q =>
      have : q ≠ pos a j := fun h => hq' (by rw [h])
      simp [muxInput, d', d, Function.update, this]
    | right q => simp [muxInput]
  have := congrFun hev j
  rw [h1, h2] at this
  simp [d, d'] at this

theorem mux_size_add_ge {n w b : ℕ} {C : Circuit (fullSignature 2 Bool) (n * w + b) w}
    (hC : IsMux b C) : n * w ≤ C.size + w := by
  classical
  have hsub : (Finset.univ : Finset (Fin (n * w))).image (Fin.castAdd b) ⊆ C.inputSupport := by
    intro u hu
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨a, j, rfl⟩ := pos_surjective p
    exact mux_reads_data_bit hC a j
  have := (Finset.card_le_card hsub).trans (inputSupport_card_le C)
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective _ _)] at this
  simpa using this

/-- **Address bits are read** (when `2^k < n` and `w ≥ 1`). -/
theorem mux_reads_addr_bit {n w b : ℕ} {C : Circuit (fullSignature 2 Bool) (n * w + b) w}
    (hC : IsMux b C) (hw : 1 ≤ w) (k : Fin b) (hk : 2 ^ (k : ℕ) < n) :
    Fin.natAdd (n * w) k ∈ C.inputSupport := by
  classical
  by_contra hn
  have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hk
  let a0 : Fin n := ⟨0, h0⟩
  let a1 : Fin n := ⟨2 ^ (k : ℕ), hk⟩
  let j0 : Fin w := ⟨0, hw⟩
  let d : Fin (n * w) → Bool := fun p => decide (p = pos a1 j0)
  have hne : a0 ≠ a1 := fun h => by
    have := congrArg Fin.val h; simp [a0, a1] at this
    have := Nat.one_le_two_pow (n := (k : ℕ)); omega
  have e0 : d (pos a0 j0) = false := by
    simp [d, pos_eq_iff, hne]
  have e1 : d (pos a1 j0) = true := by simp [d]
  have h1 := hC d a0 j0
  have h2 := hC d a1 j0
  have hev : C.eval B2 (muxInput b d a0) = C.eval B2 (muxInput b d a1) := by
    refine (C.dependsOn_eval B2) fun q hq => ?_
    induction q using Fin.addCases with
    | left q => simp [muxInput]
    | right q =>
      have hq' : q ≠ k := fun h => hn (h ▸ hq)
      have hv : (k : ℕ) ≠ q := fun h => hq' (Fin.ext h.symm)
      simp [muxInput, addrBits, a0, a1, hv]
  have := congrFun hev j0
  rw [h1, h2, e0, e1] at this
  simp at this

theorem mux_size_add_ge_addr {n w b : ℕ} {C : Circuit (fullSignature 2 Bool) (n * w + b) w}
    (hC : IsMux b C) (hw : 1 ≤ w) (hb : ∀ k : ℕ, k < b → 2 ^ k < n) :
    n * w + b ≤ C.size + w := by
  classical
  have hsub : (Finset.univ : Finset (Fin (n * w))).image (Fin.castAdd b) ∪
      (Finset.univ : Finset (Fin b)).image (Fin.natAdd (n * w)) ⊆ C.inputSupport := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨a, j, rfl⟩ := pos_surjective p
      exact mux_reads_data_bit hC a j
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      exact mux_reads_addr_bit hC hw k (hb k k.isLt)
  have hd : Disjoint ((Finset.univ : Finset (Fin (n * w))).image (Fin.castAdd b))
      ((Finset.univ : Finset (Fin b)).image (Fin.natAdd (n * w))) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h2
    have := congrArg Fin.val hk
    simp at this
    have := p.isLt
    omega
  have := (Finset.card_le_card hsub).trans (inputSupport_card_le C)
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
    Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)] at this
  simpa using this

/-- **OPEN.** The per-data-bit gate-elimination bound for shared-address MUX:
every `MUX(n, w)` circuit with `b` address bits (`2^b ≥ n`) has `size + c ≥ 2 n w`. -/
def MuxSharedOpen (c n0 : ℕ) : Prop :=
  ∀ n w b : ℕ, n0 ≤ n → n ≤ 2 ^ b → 1 ≤ w →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w + b) w, IsMux b C → 2 * n * w ≤ C.size + c

end SortVsCheck
