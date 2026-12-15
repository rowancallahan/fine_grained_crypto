module

public import SortVsCheck.Nand.BitKill

/-!
# SIDE STATEMENT (NAND basis): adaptive choice of the key to remove

The fixed-key framework (`NandKeyKill`, `NandBitKill`) always zeroes the LAST key.  Here the key may
be chosen per family: `rl σ` relabels the key blocks (`rl σ z` has key `i` equal to key `σ i` of
`z`).

Proved: `rl σ` is a bijective atom substitution, so NAND-closedness (`nandNsl_cmp`), the function
count (`M_rl`) and sorters (`isSort_rl`) are invariant under it.

OPEN Props (family-level, with an existential key):
* `NandKeyKillAdapt g w0`: some relabelling makes zeroing the last key cost `g w` functions.
* `NandBitKillAdapt c w0`: some relabelling makes zeroing every further top bit cost `c w j`.
Both imply the key-step (`nandFamBound_succ_of_adapt`, `nandKeyKillAdapt_of_bitKillAdapt`) and the
fixed-key per-family statements are the special case `σ = 1`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck BlockZero

open scoped Classical

/-! ### Relabelling the key blocks -/

/-- Key `i` of `rl σ z` is key `σ i` of `z`. -/
def rl {m w : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin (m * w) → Bool) : Fin (m * w) → Bool :=
  ofKeys fun i l => z (pos (σ i) l)

@[simp] theorem rl_pos {m w : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin (m * w) → Bool) (i : Fin m)
    (l : Fin w) : rl σ z (pos i l) = z (pos (σ i) l) := by
  simp [rl]

theorem key_rl {m w : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin (m * w) → Bool) (i : Fin m) :
    key (rl σ z) i = key z (σ i) := by
  funext l; simp [key]

theorem rl_atom {m w : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin (m * w)) :
    Atom (fun z => rl σ z p) := by
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  exact Or.inr ⟨pos (σ i) l, by funext z; simp⟩

theorem rl_one {m w : ℕ} (z : Fin (m * w) → Bool) : rl (1 : Equiv.Perm (Fin m)) z = z := by
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  simp

theorem rl_rl_symm {m w : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin (m * w) → Bool) :
    rl σ (rl σ.symm z) = z := by
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  simp

/-- (c) A sorter composed with a key relabelling is a sorter. -/
theorem isSort_rl {m w : ℕ} {F : (Fin (m * w) → Bool) → Fin (m * w) → Bool} (hF : IsSort F)
    (σ : Equiv.Perm (Fin m)) : IsSort (fun z => F (rl σ z)) := by
  intro z
  obtain ⟨⟨π, hπ⟩, hs⟩ := hF (rl σ z)
  exact ⟨⟨π.trans σ, fun i => by rw [hπ i, key_rl]; rfl⟩, hs⟩

/-- (a) NAND-closedness is preserved by the relabelling. -/
theorem nsl_rl {m w : ℕ} (σ : Equiv.Perm (Fin m)) {S : Finset (BF (m * w))} (h : NSL S) :
    NSL (S.image (precomp (rl σ))) :=
  nandNsl_cmp _ (rl_atom σ) h

theorem isWire_rl {m w : ℕ} (σ : Equiv.Perm (Fin m)) {S : Finset (BF (m * w))} {u : BF (m * w)}
    (h : IsWire S u) : IsWire (S.image (precomp (rl σ))) (fun z => u (rl σ z)) :=
  isWire_cmp _ (rl_atom σ) h

theorem M_image_le {m k : ℕ} (e : (Fin k → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (S : Finset (BF m)) :
    M (S.image (precomp e)) ≤ M S := by
  have := M_image_add_le e he S ∅ (Finset.empty_subset _) (by simp) (by simp)
  simpa using this

/-- (b) The function count is preserved by the relabelling. -/
theorem M_rl {m w : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (BF (m * w))) :
    M (S.image (precomp (rl σ))) = M S := by
  refine le_antisymm (M_image_le _ (rl_atom σ) S) ?_
  have h := M_image_le _ (rl_atom σ.symm) (S.image (precomp (rl σ)))
  rw [Finset.image_image] at h
  have e : (precomp (rl σ.symm)) ∘ (precomp (rl σ)) = (id : BF (m * w) → BF (m * w)) := by
    funext f y
    simp only [Function.comp, precomp, id]
    rw [rl_rl_symm]
  rw [e, Finset.image_id] at h
  exact h

/-! ### Removing a key after relabelling -/

theorem nandFamBound_embK {n w B : ℕ} (h : NandFamBound n w B)
    {S : Finset (BF ((n + 1) * w))} {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool}
    (hn : 2 ≤ n) (hF : IsSort F) (hS : NSL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    B ≤ M (S.image (precomp (embK n w))) := by
  refine h _ (dropMin F) hF.dropMin (nandNsl_cmp _ (embK_atom n w) hS) ?_
  intro p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  rw [dropMin_pos]
  exact isWire_cmp _ (embK_atom n w) (hW _)

/-- **OPEN.** Family-level adaptive key step: for each family some key can be removed at the cost
of `g w` functions (the removed key is the one that `rl σ` moves to the last place). -/
def NandKeyKillAdapt (g : ℕ → ℕ) (w0 : ℕ) : Prop :=
  ∀ (n w : ℕ) (S : Finset (BF ((n + 1) * w)))
    (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
    2 ≤ n → w0 ≤ w → IsSort F → NSL S → (∀ p, IsWire S (fun z => F z p)) →
      ∃ σ : Equiv.Perm (Fin (n + 1)),
        M (S.image (precomp (fun z => rl σ (embK n w z)))) + g w ≤ M S

theorem nandFamBound_succ_of_adapt {g : ℕ → ℕ} {w0 : ℕ} (h : NandKeyKillAdapt g w0) {n w B : ℕ}
    (hn : 2 ≤ n) (hw : w0 ≤ w) (hB : NandFamBound n w B) : NandFamBound (n + 1) w (B + g w) := by
  intro S F hF hS hW
  obtain ⟨σ, hσ⟩ := h n w S F hn hw hF hS hW
  have h1 := nandFamBound_embK hB hn (isSort_rl hF σ) (nsl_rl σ hS)
    (fun p => isWire_rl σ (hW p))
  rw [Finset.image_image] at h1
  have e : (precomp (embK n w)) ∘ (precomp (rl σ)) =
      (precomp (fun z => rl σ (embK n w z)) : BF ((n + 1) * w) → BF (n * w)) := rfl
  rw [e] at h1
  omega

/-- Monotonicity in the gain. -/
theorem nandKeyKillAdapt_mono {g g' : ℕ → ℕ} {w0 : ℕ} (h : NandKeyKillAdapt g w0)
    (hg : ∀ w, w0 ≤ w → g' w ≤ g w) : NandKeyKillAdapt g' w0 := by
  intro n w S F hn hw hF hS hW
  obtain ⟨σ, hσ⟩ := h n w S F hn hw hF hS hW
  exact ⟨σ, by have := hg w hw; omega⟩

/-! ### The per-bit adaptive version -/

/-- **OPEN.** Family-level adaptive per-bit step: for each family some relabelling makes every
further zeroed top bit of the last key cost `c w j`. -/
def NandBitKillAdapt (c : ℕ → ℕ → ℕ) (w0 : ℕ) : Prop :=
  ∀ (n w : ℕ) (S : Finset (BF ((n + 1) * w)))
    (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
    2 ≤ n → w0 ≤ w → IsSort F → NSL S → (∀ p, IsWire S (fun z => F z p)) →
      ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, j < w →
        M (S.image (precomp (fun z => rl σ (zeroTop n w (j + 1) z)))) + c w j ≤
          M (S.image (precomp (fun z => rl σ (zeroTop n w j z))))

theorem nandKeyKillAdapt_of_bitKillAdapt {c : ℕ → ℕ → ℕ} {w0 : ℕ} (h : NandBitKillAdapt c w0) :
    NandKeyKillAdapt (fun w => ∑ j ∈ Finset.range w, c w j) w0 := by
  intro n w S F hn hw hF hS hW
  obtain ⟨σ, hσ⟩ := h n w S F hn hw hF hS hW
  have tele : ∀ d, d ≤ w →
      M (S.image (precomp (fun z => rl σ (zeroTop n w d z)))) + ∑ j ∈ Finset.range d, c w j ≤
        M (S.image (precomp (fun z => rl σ (zeroTop n w 0 z)))) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have := hσ d (by omega)
      rw [Finset.sum_range_succ]
      omega
  refine ⟨σ, ?_⟩
  show _ + ∑ j ∈ Finset.range w, c w j ≤ _
  have h0 : M (S.image (precomp (fun z => rl σ (zeroTop n w 0 z)))) = M S := by
    rw [zeroTop_zero]
    exact M_rl σ S
  have hw' := tele w le_rfl
  have hemb : S.image (precomp (fun z => rl σ (embK n w z))) =
      (S.image (precomp (fun z => rl σ (zeroTop n w w z)))).image (precomp (embK n w)) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    simp only [Function.comp, precomp]
    rw [zeroTop, zeroOn_embK]
  have h2 := M_image_le (embK n w) (embK_atom n w)
    (S.image (precomp (fun z => rl σ (zeroTop n w w z))))
  rw [← hemb] at h2
  omega

/-! ### Fixed key is the special case `σ = 1` -/

/-- The per-family form of the fixed-key per-bit statement. -/
def NandBitKillFam (c : ℕ → ℕ → ℕ) (w0 : ℕ) : Prop :=
  ∀ (n w : ℕ) (S : Finset (BF ((n + 1) * w)))
    (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
    2 ≤ n → w0 ≤ w → IsSort F → NSL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ j, j < w →
        M (S.image (precomp (zeroTop n w (j + 1)))) + c w j ≤ M (S.image (precomp (zeroTop n w j)))

theorem nandBitKillAdapt_of_fam {c : ℕ → ℕ → ℕ} {w0 : ℕ} (h : NandBitKillFam c w0) :
    NandBitKillAdapt c w0 := by
  intro n w S F hn hw hF hS hW
  refine ⟨1, fun j hj => ?_⟩
  simp only [rl_one]
  exact h n w S F hn hw hF hS hW j hj

theorem nandBitKill_of_fam {c : ℕ → ℕ → ℕ} {w0 : ℕ} (h : NandBitKillFam c w0) :
    NandBitKill c w0 := by
  intro n w j B hn hw hj hB S F hF hS hW
  have := h n w S F hn hw hF hS hW j hj
  have := hB S F hF hS hW
  omega

/-! ### Conditional corollary -/

theorem nandKeyKill_one_of_bitKillAdapt {w0 : ℕ} (h : NandBitKillAdapt c5 w0) :
    NandKeyKill 1 w0 := by
  intro n w B hn hw hB
  have ha := nandKeyKillAdapt_of_bitKillAdapt h
  have := nandFamBound_succ_of_adapt ha hn hw hB
  intro S F hF hS hW
  have h1 := this S F hF hS hW
  have := c5_sum w
  omega

/-- **CONDITIONAL** (open: `NandBitKillAdapt c5 w0`). NAND strict separation for `n ≥ 2`,
`w ≥ max 1 w0`. -/
theorem strictSeparationNand_of_bitKillAdapt {w0 n w : ℕ} (h : NandBitKillAdapt c5 w0)
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hw0 : w0 ≤ w) : StrictSeparationNand n w :=
  strictSeparationNand_of_keyKill (nandKeyKill_one_of_bitKillAdapt h) hn hw hw0

/-! ### Good keys by pigeonhole -/

/-- If at every bit `j < w` at most two keys are bad and `2w < n + 1`, some key is good at every
bit. -/
theorem exists_good_key {n w : ℕ} (bad : ℕ → Finset (Fin (n + 1)))
    (hbad : ∀ j, j < w → (bad j).card ≤ 2) (hn : 2 * w < n + 1) :
    ∃ k : Fin (n + 1), ∀ j, j < w → k ∉ bad j := by
  have hc : (Finset.biUnion (Finset.range w) bad).card ≤ 2 * w := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ j ∈ Finset.range w, (bad j).card ≤ ∑ _j ∈ Finset.range w, 2 :=
          Finset.sum_le_sum fun j hj => hbad j (Finset.mem_range.1 hj)
      _ = 2 * w := by simp [mul_comm]
  have hlt : (Finset.biUnion (Finset.range w) bad).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨k, fun j hj hkj => hk ?_⟩
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hkj⟩

end SortVsCheck.Nand
