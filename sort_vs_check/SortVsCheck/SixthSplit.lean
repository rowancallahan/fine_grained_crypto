module

public import SortVsCheck.TheLemmaWeak
public import SortVsCheck.AstraLoss

/-!
# Splitting the sixth class (long keys)

Pieces from ASTRA_CHANNEL.md ("split of the hard atom, long keys only"):

* `S1 m0`  base: `SortFamBound 2 m0 (6*m0 − 4)`.
* `S2`     five: at every interior pair some tie value loses `≥ 5` (PAIR_FIVE, being formalised).
* `S3`     exactness (PROVED here from `S2` and minimality): `s3_exact`.
* `S4`     rigid five: if a tie at an interior pair loses exactly 5, every lost gate is of
           "S4 type" (an output at level `j`, a reader of pair `j`, or a swap class
           output ⊕ literal of pair `j`).
* `S5 m0`  carry: for widths `> m0`, a minimal counterexample has an interior pair `j` such that
           every tie at `j` losing `≥ 5` also loses a gate that is not of S4 type.
* Assembly (PROVED): `sixthSplit_assembly : S1 m0 → S2 → S4 → S5 m0 → ∀ m ≥ m0, SortFamBound 2 m (6m−4)`.

**Wording changes against the channel (old / new / why).**
1. S2: old "every non-top tie loses ≥ 5"; new "at every *interior* pair, *some* tie value loses
   ≥ 5". Why: that is what PAIR_FIVE claims (one value, interior pairs).
2. S3: old "every non-top tie (both values) loses exactly 5"; new "for every interior pair, the
   value given by S2 loses exactly 5 and its residual has exactly `6(m−1) − 4` classes;
   `N = 6m − 5`". Why: S2 gives one value only; the other value is only known to lose `≤ 5`.
3. S4: old "the lost classes are exactly 2 outputs, 2 readers, 1 swap"; new "every lost gate is
   of S4 type". Why: the assembly only needs the inclusion, and the exact composition is a
   separate (stronger) statement.
4. S5: old "some interior pair has a sixth class outside the S4 five that becomes trivial or
   merges"; new "some interior pair `j` such that every tie at `j` with loss `≥ 5` loses a gate
   not of S4 type". Why: the sixth must occur at the tie that S2 supplies, whose value S5 does not
   know; quantifying over both values (with loss `≥ 5`) makes S4 + S5 contradict S3.
Ties at value 1 are ties at value 0 of the dual family (`N` and the sorter wires are preserved),
so all statements are phrased at value 0 for an arbitrary sorter family `T`, applied to `S` and to
`S.image dual`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Interior pair of width `w + 2`. -/
def Interior {w : ℕ} (j : Fin (w + 2)) : Prop := 0 < j.val ∧ j.val < w + 1

/-- Sorter family of width `w + 2`. -/
def SortFam (w : ℕ) (T : Finset (BF (2 * (w + 2)))) : Prop :=
  SL T ∧ ∀ p, IsWire T (fun z => sort2 (w + 2) z p)

/-- **S1 (base).** -/
def S1 (m0 : ℕ) : Prop := SortFamBound 2 m0 (6 * m0 - 4)

/-- **S2 (five).** At every interior pair some tie value loses at least five classes. -/
def S2 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → ∀ j : Fin (w + 2), Interior j →
    N (S.image (precomp (embAt w j))) + 5 ≤ N S ∨
      N ((S.image dual).image (precomp (embAt w j))) + 5 ≤ N S

/-- Output `r` (0 = min, 1 = max) at level `j`, and literal `r` of pair `j`. -/
def outJ (w : ℕ) (r : Fin 2) (j : Fin (w + 2)) : BF (2 * (w + 2)) := fun z => sort2 (w + 2) z (pos r j)
def litJ (w : ℕ) (r : Fin 2) (j : Fin (w + 2)) : BF (2 * (w + 2)) := fun z => z (pos r j)

/-- S4 type: an output at level `j`, a reader of pair `j`, or a swap class output ⊕ literal. -/
def S4Type {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) (i : ℕ) : Prop :=
  (∃ r : Fin 2, norm (g i) = norm (outJ w r j)) ∨
  (∃ (r : Fin 2) (b : Bool), U i = (fun z => xor b (litJ w r j z)) ∨
    V i = (fun z => xor b (litJ w r j z))) ∨
  (∃ r s : Fin 2, norm (g i) = norm (fun z => xor (outJ w r j z) (litJ w s j z)))

/-- **S4 (rigid five).** A tie at an interior pair losing exactly five loses only S4-type gates. -/
def S4 : Prop :=
  ∀ w : ℕ, ∀ T : Finset (BF (2 * (w + 2))), SortFam w T →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der T k g op U V → ∀ j : Fin (w + 2), Interior j →
      N (T.image (precomp (embAt w j))) + 5 = N T →
      ∀ i < k, lostGate (embAt w j) g i → S4Type j g U V i

/-- **S5 (carry).** For widths `w + 2 > m0`, a minimal counterexample has an interior pair at which
every tie losing at least five also loses a non-S4-type gate. -/
def S5 (m0 : ℕ) : Prop :=
  ∀ w : ℕ, m0 < w + 2 → SortFamBound 2 (w + 1) (6 * (w + 1) - 4) →
    ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → N S + 5 ≤ 6 * (w + 2) →
    ∃ j : Fin (w + 2), Interior j ∧
      ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 2))), Der T k g op U V →
        N (T.image (precomp (embAt w j))) + 5 ≤ N T →
        ∃ i < k, lostGate (embAt w j) g i ∧ ¬ S4Type j g U V i

theorem sortFam_dual {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (h : SortFam w S) :
    SortFam w (S.image dual) := ⟨sl_dual h.1, sort2_dual_wires h.2⟩

/-- **S3 (exactness), proved.** In a minimal counterexample, `N = 6m − 5`, and at every interior pair
the tie given by `S2` loses exactly five with an extremal residual. -/
theorem s3_exact (h2 : S2) {w : ℕ} (hmin : SortFamBound 2 (w + 1) (6 * (w + 1) - 4))
    {S : Finset (BF (2 * (w + 2)))} (hS : SortFam w S) (hN : N S + 5 ≤ 6 * (w + 2))
    (hw : 1 ≤ w) :
    N S + 5 = 6 * (w + 2) ∧
    ∀ j : Fin (w + 2), Interior j → ∃ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) ∧
      N (T.image (precomp (embAt w j))) + 5 = N S ∧
      N (T.image (precomp (embAt w j))) = 6 * (w + 1) - 4 := by
  have hj : ∀ j : Fin (w + 2), Interior j → ∃ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) ∧
      N (T.image (precomp (embAt w j))) + 5 = N S ∧
      N (T.image (precomp (embAt w j))) = 6 * (w + 1) - 4 := by
    intro j hj
    have a := twoKeyN_iff.mp hmin _ (tie0_fam j hS.1 hS.2).1 (tie0_fam j hS.1 hS.2).2
    have b := twoKeyN_iff.mp hmin _ (tie1_fam j hS.1 hS.2).1 (tie1_fam j hS.1 hS.2).2
    rcases h2 w S hS j hj with h | h
    · exact ⟨S, Or.inl rfl, by omega, by omega⟩
    · exact ⟨S.image dual, Or.inr rfl, by omega, by omega⟩
  refine ⟨?_, hj⟩
  obtain ⟨T, -, h1, h2'⟩ := hj ⟨1, by omega⟩ ⟨by simp, by simp; omega⟩
  omega

/-- One step of the assembly. -/
theorem sixthSplit_step {m0 : ℕ} (h2 : S2) (h4 : S4) (h5 : S5 m0) {w : ℕ} (hw : m0 < w + 2)
    (hmin : SortFamBound 2 (w + 1) (6 * (w + 1) - 4)) :
    SortFamBound 2 (w + 2) (6 * (w + 2) - 4) := by
  refine twoKeyN_iff.mpr fun S hS hW => ?_
  by_contra hlt
  have hS' : SortFam w S := ⟨hS, hW⟩
  have hN : N S + 5 ≤ 6 * (w + 2) := by omega
  obtain ⟨j, hj, hcarry⟩ := h5 w hw hmin S hS' hN
  have hT : ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) → SortFam w T ∧ N T = N S := by
    rintro T (rfl | rfl)
    · exact ⟨hS', rfl⟩
    · exact ⟨sortFam_dual hS', N_dual S⟩
  have five : ∃ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) ∧
      N (T.image (precomp (embAt w j))) + 5 ≤ N T := by
    rcases h2 w S hS' j hj with h | h
    · exact ⟨S, Or.inl rfl, h⟩
    · exact ⟨S.image dual, Or.inr rfl, by rw [N_dual]; exact h⟩
  obtain ⟨T, hTS, h5T⟩ := five
  obtain ⟨hTf, hTN⟩ := hT T hTS
  have lo := twoKeyN_iff.mp hmin _ (tie0_fam j hTf.1 hTf.2).1 (tie0_fam j hTf.1 hTf.2).2
  have exact5 : N (T.image (precomp (embAt w j))) + 5 = N T := by omega
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hTf.1
  obtain ⟨i, hi, hl, hn⟩ := hcarry T hTS k g op U V D h5T
  exact hn (h4 w T hTf k g op U V D j hj exact5 i hi hl)

/-- **Assembly.** `S1 m0`, `S2`, `S4`, `S5 m0` give `6m − 4` for every `m ≥ m0`. -/
theorem sixthSplit_assembly {m0 : ℕ} (h1 : S1 m0) (h2 : S2) (h4 : S4) (h5 : S5 m0) :
    ∀ k, SortFamBound 2 (m0 + k) (6 * (m0 + k) - 4)
  | 0 => by simpa [S1] using h1
  | k + 1 => by
    rcases Nat.lt_or_ge (m0 + k) 1 with h | h
    · -- `m0 + k = 0`: width 1 has bound `6 − 4 = 2`, from the base at width 1 via `sl_two_key`.
      obtain ⟨rfl, rfl⟩ : m0 = 0 ∧ k = 0 := by omega
      intro S F hF hS hW
      have e := hF.eq_sort2
      have hW' : ∀ p, IsWire S (fun z => sort2 1 z p) := fun p => by
        have := hW p; rwa [e] at this
      have := sl_two_key 1 S hS hW'
      omega
    · have := sixthSplit_step h2 h4 h5 (w := m0 + k - 1) (by omega)
        (by rw [show m0 + k - 1 + 1 = m0 + k by omega]; exact sixthSplit_assembly h1 h2 h4 h5 k)
      rwa [show m0 + k - 1 + 2 = m0 + (k + 1) by omega] at this

end SortVsCheck

#print axioms SortVsCheck.s3_exact
#print axioms SortVsCheck.sixthSplit_assembly
