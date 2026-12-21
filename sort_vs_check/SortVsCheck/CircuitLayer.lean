module

public import SortVsCheck.TwoKeyReaderCount

/-!
# Circuit layer: readers, local degeneracy, Lemma D

The gate-list layer already exists as `Theta.Der S k g op U V` (distinct non-trivial classes `g i`,
each a gate `op i (U i) (V i)` of wires that are trivial or earlier gates). `LocalDegen j g U V i`
(`TwoKeyReaderCount`) is the syntactic form of "gate `i` is degenerate under the pair tie at `j`".

* `lemmaD_local` (**Lemma D**, proved): the classes of a derivation are distinct by construction, and
  `N (fam restricted by the tie) + #LocalDegen gates ≤ N fam`. It is `degenerate_drop` composed with
  `degen_of_local`, so no new merge argument is needed.
* `lemmaD_atom`: the same for any atom substitution and the `Degen` form (so it covers
  `precomp (upd x c)` as well as `embAt`).
* `der_le_N`: a derivation of `k` gates gives `k ≤ N S`.
* `DegSix` (OPEN) is the circuit-level atom; it is the same statement as `TwoKeyPairTieCount`
  and gives three-key separation through the existing chain.
* `MaskedTopReader` (OPEN): the sub-claim at the end of `data/core/STATUS_atom.md`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- A derivation of `k` gates gives `k ≤ N S`. -/
theorem der_le_N {m k : ℕ} {S : Finset (BF m)} {g : ℕ → BF m} {op : ℕ → Bool → Bool → Bool}
    {U V : ℕ → BF m} (D : Der S k g op U V) : k ≤ N S := by
  have : (Finset.range k).image g ⊆ (S.image norm).filter (fun f => ¬Triv f) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi' := Finset.mem_range.1 hi
    obtain ⟨f, hf, e'⟩ := D.mem i hi'
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, e'⟩, D.nt i hi'⟩
  have hc := Finset.card_le_card this
  rw [Finset.card_image_of_injOn (fun i hi j hj h => D.inj i (Finset.mem_range.1 hi) j
    (Finset.mem_range.1 hj) h), Finset.card_range] at hc
  exact hc

/-- **Lemma D** for any atom substitution, in the `Degen` form. -/
theorem lemmaD_atom {n m k : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} {g U V : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < k ∧ Degen e g U V i) :
    N (S.image (precomp e)) + I.card ≤ N S :=
  degenerate_drop e he D I hI

/-- **Lemma D** (pair tie). Each gate that reads a tie bit, reads a constant gate, or has merged
inputs is a kill. -/
theorem lemmaD_local {w k : ℕ} (j : Fin (w + 2)) {S : Finset (BF (2 * (w + 2)))}
    {g U V : ℕ → BF (2 * (w + 2))} {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V)
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < k ∧ LocalDegen j g U V i) :
    N (S.image (precomp (embAt w j))) + I.card ≤ N S :=
  lemmaD_atom (embAt w j) (embAt_atom w j) D I fun i hi =>
    ⟨(hI i hi).1, degen_of_local j g U V op i (D.gate i (hI i hi).1) (hI i hi).2⟩

/-- **OPEN (DegSix); REFUTED at table level: `SortVsCheck.CircTest.astraAllPairs_tables` (AstraAllPairs.lean) is a 74-gate width-3 sorter with local count 5 at every pair and both constants. A formal `¬` needs the gate-list ↔ `Theta.Der` bridge (CircTestBridge.lean, steps (b), (c)); not yet proved.** Every derivation of a two-key sorter family of width at least 3 (and of its
dual) has a pair `j` with six locally degenerate gates under the tie. Same statement as
`TwoKeyPairTieCount`. -/
def DegSix : Prop := TwoKeyPairTieCount

theorem degSix_imp_pairSix (H : DegSix) : TwoKeyPairSixFrom1 :=
  twoKeyPairSixFrom1_of_degenerate (pairDegenerate_of_count H)

theorem strictSeparation_three_of_degSix (H : DegSix) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_pairCount H hW

/-- Gate `i` merges non-locally under `e`: its restriction is non-trivial and equals, up to
complement, the restriction of an earlier gate. -/
def NonLocalMerge {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (g : ℕ → BF m) (i : ℕ) : Prop :=
  ∃ l < i, ¬Triv (precomp e (g l)) ∧ norm (precomp e (g l)) = norm (precomp e (g i))

/-- The hypotheses of the masked-reader case for the top-pair bit `a_top`/`b_top` = `pos r 0`:
exactly one gate `i` has an input computing `±` that bit (in a derivation gates are non-trivial,
so such an input is a literal wire), and `g i = bit ⊕ h` with `h` independent of the top pair. -/
def MaskedReader {w : ℕ} (r : Fin 2) (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
    (U V : ℕ → BF (2 * (w + 2))) (i : ℕ) : Prop :=
  i < k ∧
  (∃ b, U i = (fun z => xor b (z (pos r (0 : Fin (w + 2))))) ∧
    (∀ z (r' : Fin 2) c, V i (Function.update z (pos r' (0 : Fin (w + 2))) c) = V i z)) ∧
  (op i = xor ∨ op i = fun a b => !xor a b) ∧
  (∀ i' < k, (∃ b, U i' = (fun z => xor b (z (pos r (0 : Fin (w + 2))))) ∨
        V i' = (fun z => xor b (z (pos r (0 : Fin (w + 2)))))) → i' = i)

/-- **OPEN (MaskedTopReaderLocal).** In a derivation of a two-key sorter family of width
`w + 2 ≥ 3` with a masked reader of a top-pair bit (`MaskedReader`), six gates are `LocalDegen`
under the top tie. (Cone-minimality is not encoded.) -/
def MaskedTopReaderLocal : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 2))), Der S k g op U V →
    ∀ (r : Fin 2) (i : ℕ), MaskedReader r k g op U V i →
      ∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i' ∈ I, i' < k ∧ LocalDegen (0 : Fin (w + 2)) g U V i'

/-- **OPEN (MaskedTopReader).** As `MaskedTopReaderLocal`, but the six may be `LocalDegen` gates
or non-local merges under the top tie. -/
def MaskedTopReader : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 2))), Der S k g op U V →
    ∀ (r : Fin 2) (i : ℕ), MaskedReader r k g op U V i →
      ∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i' ∈ I, i' < k ∧
        (LocalDegen (0 : Fin (w + 2)) g U V i' ∨ NonLocalMerge (embAt w 0) g i')

end SortVsCheck

#print axioms SortVsCheck.lemmaD_local
#print axioms SortVsCheck.strictSeparation_three_of_degSix
