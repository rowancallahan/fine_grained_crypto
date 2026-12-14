module

public import SortVsCheck.ManyKey

/-!
# Lifting lemmas for the class-counting framework

`SortLB n w B` : every straight-line family containing all outputs of a sorter of `n` keys of
`w` bits has at least `B` non-trivial classes.

* `SortLB.bit`  : `SortLB n (w+1) B → SortLB n (w+2) (B + 2n)`  (for `2 ≤ n`).
* `SortLB.key`  : `SortLB n w B → SortLB (n+1) w (B + w)`        (for `1 ≤ n`).
* circuit corollaries `SortLB.circuit`, `SortLB.circuit_B2`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-- Class-counting lower bound `B` for sorting `n` keys of `w` bits. -/
def SortLB (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ N S

/-! ### Bit lifting -/

theorem SortLB.bit {n w B : ℕ} (hn : 2 ≤ n) (h : SortLB n (w + 1) B) :
    SortLB n (w + 2) (B + 2 * n) := by
  intro S F hF hS hW
  have hl := layer hn hF hS hW
  have := h (S.image (precomp (emb0n n (w + 1)))) (lowSort F) hF.lowSort
    (sl_cmp _ (emb0n_atom n (w + 1)) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      rw [lowSort_pos]
      exact isWire_cmp _ (emb0n_atom n (w + 1)) (hW _))
  omega

/-! ### Circuit corollaries -/

universe v

theorem SortLB.circuit {n w B : ℕ} (h : SortLB n w B) {σ : Signature.{v}}
    (I : Interpretation σ Bool) (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2)
    (hs : Sorts I C) : B ≤ C.size := by
  have hb := h (gateSet C.program I) (C.eval I) hs
    (sl_gateSet C.program I hC) (fun p => isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

theorem SortLB.circuit_B2 {n w B : ℕ} (h : SortLB n w B)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hs : Sorts B2 C) : B ≤ C.size :=
  h.circuit B2 C (fanInAtMost_two_full C.program) hs

end SortVsCheck
