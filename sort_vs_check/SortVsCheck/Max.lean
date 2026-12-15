module

public import SortVsCheck.Basis.Lift
public import SortVsCheck.CheckerLower
public import SortVsCheck.SmallCases

/-!
# Sorting is at least as hard as MAX, in any basis

The last output key of a sorter is the maximum input key. Output wires are free in a CSLib
circuit, so restricting a sorter to its last key block gives a MAX circuit of no larger size.

* `ComputesMax I C`: `C : Circuit σ (n * w) w` outputs (the bits of) a key of maximal value.
* `exists_max_of_sorter`: `Sorts I S → ∃ C, ComputesMax I C ∧ C.size ≤ S.size`.
* `sorter_ge_of_max_lower`, `sorter_ge_of_max_lower_b2`, `sorter_ge_of_max_lower_nand`.
* `max_size_ge`: a fan-in-2 MAX circuit has at least `(n - 1) * w` gates (`n - 1` for `w = 1`).
* Small verified circuits (`max21_b2`, `max31_b2`, `max21_nand`, `max31_nand`).
-/

@[expose] public section

namespace SortVsCheck.Max
open Cslib.Circuits SortVsCheck SortVsCheck.GateBasis

/-- `C` outputs a key of maximal value (bit `0` most significant). -/
def ComputesMax {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) w) : Prop :=
  ∀ x, ∃ i : Fin n, (∀ k, val (key x k) ≤ val (key x i)) ∧ (fun j => C.eval I x j) = key x i

instance {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ} (C : Circuit σ (n * w) w) :
    Decidable (ComputesMax I C) := by
  unfold ComputesMax; infer_instance

/-- Restrict a sorter to its last key block. -/
def lastBlock {σ : Signature} {n w : ℕ} (hn : 0 < n) (S : Circuit σ (n * w) (n * w)) :
    Circuit σ (n * w) w :=
  ⟨S.program, fun j => S.outputs (pos ⟨n - 1, by omega⟩ j)⟩

theorem lastBlock_size {σ : Signature} {n w : ℕ} (hn : 0 < n) (S : Circuit σ (n * w) (n * w)) :
    (lastBlock hn S).size = S.size := rfl

theorem exists_max_of_sorter {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ} (hn : 0 < n)
    {S : Circuit σ (n * w) (n * w)} (hS : Sorts I S) :
    ∃ C : Circuit σ (n * w) w, ComputesMax I C ∧ C.size ≤ S.size := by
  refine ⟨lastBlock hn S, fun x => ?_, le_of_eq (lastBlock_size hn S)⟩
  obtain ⟨⟨π, hπ⟩, hs⟩ := hS x
  set L : Fin n := ⟨n - 1, by omega⟩
  refine ⟨π L, fun k => ?_, ?_⟩
  · have h1 := hs ((π.symm k)) L (by simp [Fin.le_def, L]; have := (π.symm k).isLt; omega)
    rw [hπ, Equiv.apply_symm_apply] at h1
    rw [hπ L] at h1
    exact h1
  · rw [← hπ L]
    funext j
    rfl

/-- Any lower bound for MAX circuits is a lower bound for sorters, in any basis. -/
theorem sorter_ge_of_max_lower {σ : Signature} {I : Interpretation σ Bool} {n w L : ℕ}
    (hn : 0 < n)
    (hL : ∀ C : Circuit σ (n * w) w, ComputesMax I C → L ≤ C.size)
    (S : Circuit σ (n * w) (n * w)) (hS : Sorts I S) : L ≤ S.size := by
  obtain ⟨C, hC, hs⟩ := exists_max_of_sorter hn hS
  exact (hL C hC).trans hs

theorem sorter_ge_of_max_lower_b2 {n w L : ℕ} (hn : 0 < n)
    (hL : ∀ C : Circuit (fullSignature 2 Bool) (n * w) w, ComputesMax B2 C → L ≤ C.size)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hS : Sorts B2 S) : L ≤ S.size :=
  sorter_ge_of_max_lower hn hL S hS

theorem sorter_ge_of_max_lower_nand {n w L : ℕ} (hn : 0 < n)
    (hL : ∀ C : Circuit Nand.nandSig (n * w) w, ComputesMax Nand.nandI C → L ≤ C.size)
    (S : Circuit Nand.nandSig (n * w) (n * w)) (hS : Sorts Nand.nandI S) : L ≤ S.size :=
  sorter_ge_of_max_lower hn hL S hS

/-! ### Trivial lower bound: every input bit is essential -/

theorem max_essential {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ}
    {C : Circuit σ (n * w) w} (hC : ComputesMax I C) (p : Fin (n * w)) :
    Cslib.Circuits.EssentialAt (C.eval I) p := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  refine ⟨unitKeys (fun _ => false) j, unitKeys (fun t => decide (t = i)) j, ?_, fun he => ?_⟩
  · intro k hk
    obtain ⟨t, j', rfl⟩ := pos_surjective k
    simp only [unitKeys, ofKeys_pos, Bool.false_and]
    by_cases ht : t = i
    · subst ht
      have : j' ≠ j := fun e => hk (by rw [e])
      simp [this]
    · simp [ht]
  · obtain ⟨a, ha, ea⟩ := hC (unitKeys (fun _ => false) j)
    obtain ⟨b, hb, eb⟩ := hC (unitKeys (fun t => decide (t = i)) j)
    have h0 : val (key (unitKeys (fun _ => false) j) a) = 0 :=
      val_key_unitKeys_zero _ _ _ rfl
    have h1 := hb i
    have h2 := val_key_unitKeys_pos (fun t => decide (t = i)) j i (by simp)
    have e : key (unitKeys (fun _ => false) j) a = key (unitKeys (fun t => decide (t = i)) j) b := by
      rw [← ea, ← eb]; exact congrFun he.symm.symm |> fun _ => by
        funext j'; exact congrFun he j'
    rw [← e, h0] at h1
    omega

/-- **MAX needs `(n - 1) * w` gates** over any fan-in-2 basis: all `n * w` input bits are
essential, and a fan-in-2 circuit with `w` outputs has at most `w + size` supporting inputs. For
`w = 1` this is `n - 1` (the OR of `n` bits). -/
theorem max_size_ge_of_fanIn {σ : Signature.{0}} {I : Interpretation σ Bool} {n w : ℕ}
    (C : Circuit σ (n * w) w) (hC : C.FanInAtMost 2) (h : ComputesMax I C) :
    (n - 1) * w ≤ C.size := by
  have hb := C.essential_le_size (interpretation := I) (target := C.eval I)
    (selected := Finset.univ) (fun _ => rfl) (fun p _ => max_essential h p) hC
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  have : n * w = (n - 1) * w + w ∨ n = 0 := by
    rcases n with _ | n
    · right; rfl
    · left; simp [Nat.succ_mul]
  rcases this with h' | h'
  · omega
  · subst h'; simp

theorem max_size_ge {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) w)
    (h : ComputesMax B2 C) : (n - 1) * w ≤ C.size :=
  max_size_ge_of_fanIn C (fanInAtMost_two_full C.program) h

/-- Corollary: a B2 sorter has at least `(n - 1) * w` gates. -/
theorem sorter_size_ge_max {n w : ℕ} (hn : 0 < n)
    (S : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hS : Sorts B2 S) :
    (n - 1) * w ≤ S.size :=
  sorter_ge_of_max_lower_b2 hn (fun _ hC => max_size_ge _ hC) S hS

/-! ### Sanity circuits -/

open SmallCases in
/-- MAX of two 1-bit keys is OR. -/
def max21_b2 : Circuit (fullSignature 2 Bool) (2 * 1) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.input ⟨1, by decide⟩)),
    fun _ => (.gate ⟨0, by decide⟩)⟩

open SmallCases in
/-- MAX of three 1-bit keys. -/
def max31_b2 : Circuit (fullSignature 2 Bool) (3 * 1) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.input ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨0, by decide⟩) (.input ⟨2, by decide⟩)),
    fun _ => (.gate ⟨1, by decide⟩)⟩

theorem max21_b2_correct : ComputesMax B2 max21_b2 := by decide
theorem max31_b2_correct : ComputesMax B2 max31_b2 := by decide
theorem max21_b2_size : max21_b2.size = 1 := by decide
theorem max31_b2_size : max31_b2.size = 2 := by decide

/-- OR as NAND: `nand(¬a, ¬b)`; 3 gates. -/
def max21_nand : Circuit Nand.nandSig (2 * 1) 1 := Nand.mk 2 1 [(0, 0), (1, 1), (2, 3)] ![4]

/-- OR of three bits in NAND; 6 gates. -/
def max31_nand : Circuit Nand.nandSig (3 * 1) 1 :=
  Nand.mk 3 1 [(0, 0), (1, 1), (2, 2), (3, 4), (6, 6), (7, 5)] ![8]

theorem max21_nand_correct : ComputesMax Nand.nandI max21_nand := by decide
theorem max31_nand_correct : ComputesMax Nand.nandI max31_nand := by decide
theorem max21_nand_size : max21_nand.size = 3 := by decide
theorem max31_nand_size : max31_nand.size = 6 := by decide

end SortVsCheck.Max
