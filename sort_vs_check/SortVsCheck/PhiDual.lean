module

public import SortVsCheck.Phi
public import SortVsCheck.PhiSep
public import SortVsCheck.Cell33L7

/-!
# `Φ` is duality-invariant; the two-sided lemma K

The duality `f ↦ dual f = ¬ f(¬ ·)` (`Cell33L7`) preserves straight-line families
(`sl_dual`), sorters (`IsSort.dualSort`), and, as proved here, the measure `Φ`:
`Phi (S.image dual) (O.image dualN) = Phi S O` for a family `S` and a normalised class set `O`,
where `dualN f = norm (dual f)`.  The reason: as a vector over `ZMod 2`, `dual f = 1 + f ∘ negIn`,
`negIn` is affine so `g ↦ g ∘ negIn` is a linear automorphism of the function space preserving the
base space `span (1, inputs)`, and adding `1` stays inside it.

`PhiLemmaK2 K` (OPEN) is lemma K with both sides: the zeroed key may be set to `0^w` (side
`false`) or `1^w` (side `true`).  The `true` side is modelled as the zero-restriction rank loss of
the dual family `S.image dual` with the dual sorter `dualSort F`.  Since
`dual f (ψ z) = ¬ f (¬ ψ z)`, this is the restriction of `S` that sets the key `σ.symm last` to
`1^w` and complements the remaining coordinates; complementing coordinates is a linear
automorphism preserving the base space, so the rank loss is that of the `1^w` fixing.

All theorems below that use `PhiLemmaK2` / `PhiBase2` are CONDITIONAL on those open Props.
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

/-- Dual of a class: `norm (dual f)`. -/
noncomputable def dualN {m : ℕ} (f : BF m) : BF m := norm (dual f)

theorem norm_norm' {m : ℕ} (f : BF m) : norm (norm f) = norm f := by
  rcases norm_cases f with h | h
  · exact congrArg norm h
  · exact (congrArg norm h).trans (norm_not f)

theorem dualN_dualN {m : ℕ} (f : BF m) : dualN (dualN f) = norm f := by
  unfold dualN
  have := norm_dual (dual f)
  rw [dual_dual] at this
  exact this.symm

/-! ### The linear automorphism `g ↦ g ∘ negIn` -/

/-- `negIn` as an equivalence. -/
def negEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  ⟨negIn, negIn, negIn_negIn, negIn_negIn⟩

/-- `g ↦ g ∘ negIn` on `PV m`. -/
def Lneg (m : ℕ) : PV m ≃ₗ[ZMod 2] PV m :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (negEquiv m)

theorem Lneg_apply {m : ℕ} (g : PV m) (z : Fin m → Bool) : Lneg m g z = g (negIn z) := rfl

theorem Lneg_zv {m : ℕ} (f : BF m) : Lneg m (zv f) = zv (fun z => f (negIn z)) := by
  funext z; rfl

theorem zv_dual {m : ℕ} (f : BF m) : zv (dual f) = 1 + Lneg m (zv f) := by
  have : dual f = fun z => !f (negIn z) := rfl
  rw [this, zv_not, Lneg_zv]

theorem Lneg_one {m : ℕ} : Lneg m (1 : PV m) = 1 := by
  funext z; rfl

theorem map_Lneg_baseSp_le (m : ℕ) : (baseSp m).map (Lneg m).toLinearMap ≤ baseSp m := by
  unfold baseSp
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  rcases hv with rfl | ⟨p, rfl⟩
  · show Lneg m 1 ∈ _
    rw [Lneg_one]; exact one_mem_baseSp m
  · show Lneg m _ ∈ _
    rw [Lneg_zv]
    have : zv (fun z : Fin m → Bool => (negIn z) p) = 1 + zv (fun x : Fin m → Bool => x p) := by
      rw [← zv_not]; rfl
    rw [this]
    exact Submodule.add_mem _ (one_mem_baseSp m) (input_mem_baseSp p)

/-! ### `Φ S O ≤ Φ (dual S) (dual O)` and invariance -/

theorem dualN_nonOut {m : ℕ} {S O : Finset (BF m)} (hO : ∀ o ∈ O, norm o = o) {f : BF m}
    (hf : f ∈ nonOut S O) : dualN f ∈ nonOut (S.image dual) (O.image dualN) := by
  simp only [nonOut, Finset.mem_filter, Finset.mem_image] at hf ⊢
  obtain ⟨⟨s, hs, rfl⟩, hT, hnO⟩ := hf
  refine ⟨⟨dual s, ⟨s, hs, rfl⟩, ?_⟩, ?_, ?_⟩
  · unfold dualN; exact norm_dual s
  · unfold dualN
    rw [triv_norm, triv_dual_iff]; exact hT
  · rintro ⟨o, ho, h⟩
    apply hnO
    have h2 := congrArg dualN h
    rw [dualN_dualN, dualN_dualN, norm_norm'] at h2
    rw [← h2, hO o ho]; exact ho

theorem dualN_outIn {m : ℕ} {S O : Finset (BF m)} {f : BF m}
    (hf : f ∈ outIn S O) : dualN f ∈ outIn (S.image dual) (O.image dualN) := by
  simp only [outIn, Finset.mem_filter, Finset.mem_image] at hf ⊢
  obtain ⟨⟨s, hs, rfl⟩, hT, hO⟩ := hf
  refine ⟨⟨dual s, ⟨s, hs, rfl⟩, ?_⟩, ?_, ⟨_, hO, rfl⟩⟩
  · unfold dualN; exact norm_dual s
  · unfold dualN
    rw [triv_norm, triv_dual_iff]; exact hT

theorem mem_norm_fix {m : ℕ} {S : Finset (BF m)} {f : BF m} (hf : f ∈ S.image norm) :
    norm f = f := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hf
  exact norm_norm' s

theorem phi_le_dual {m : ℕ} {S O : Finset (BF m)} (hO : ∀ o ∈ O, norm o = o) :
    Phi S O ≤ Phi (S.image dual) (O.image dualN) := by
  have hcard : (outIn S O).card ≤ (outIn (S.image dual) (O.image dualN)).card := by
    refine Finset.card_le_card_of_injOn dualN (fun f hf => dualN_outIn hf) ?_
    intro a ha b hb hab
    have ha' := mem_norm_fix (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
    have hb' := mem_norm_fix (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
    have := congrArg dualN hab
    rw [dualN_dualN, dualN_dualN, ha', hb'] at this
    exact this
  have hsp : (usp S O).map (Lneg m).toLinearMap ≤ usp (S.image dual) (O.image dualN) := by
    unfold usp
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with hv | ⟨f, hf, rfl⟩
    · have h1 : (Lneg m).toLinearMap v ∈ baseSp m :=
        map_Lneg_baseSp_le m (Submodule.mem_map_of_mem (Submodule.subset_span hv))
      exact baseSp_le_usp _ _ h1
    · have hf' : f ∈ nonOut S O := hf
      have h1 := dualN_nonOut hO hf'
      have h2 := zv_nonOut_mem h1
      have h3 := one_mem_usp (S.image dual) (O.image dualN)
      have e : zv (dualN f) = zv (dual f) ∨ zv (dualN f) = 1 + zv (dual f) := zv_norm _
      have key : Lneg m (zv f) = zv (dual f) - 1 := by rw [zv_dual]; ring
      have hz : zv (dual f) ∈ usp (S.image dual) (O.image dualN) := by
        rcases e with e | e
        · rw [← e]; exact h2
        · have : zv (dual f) = zv (dualN f) - 1 := by rw [e]; ring
          rw [this]; exact Submodule.sub_mem _ h2 h3
      show Lneg m (zv f) ∈ _
      rw [key]; exact Submodule.sub_mem _ hz h3
  have hfr : Module.finrank (ZMod 2) (usp S O) ≤
      Module.finrank (ZMod 2) (usp (S.image dual) (O.image dualN)) := by
    rw [← LinearEquiv.finrank_map_eq (Lneg m) (usp S O)]
    exact Submodule.finrank_mono hsp
  unfold Phi phiRank
  omega

theorem outClasses_dualSort {n w : ℕ} (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool) :
    outClasses (dualSort F) = (outClasses F).image dualN := by
  ext a
  simp only [outClasses, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    refine ⟨_, ⟨pos (Fin.rev i) j, rfl⟩, ?_⟩
    rw [dualSort_wire F i j]
    unfold dualN
    exact (norm_dual _).symm
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    refine ⟨pos (Fin.rev i) j, ?_⟩
    have := dualSort_wire F (Fin.rev i) j
    rw [Fin.rev_rev] at this
    rw [this]
    unfold dualN
    exact norm_dual _

/-- **`Φ` is duality-invariant** (for a norm-closed class set `O`). -/
theorem phi_dual_eq {m : ℕ} {S O : Finset (BF m)} (hO : ∀ o ∈ O, norm o = o) :
    Phi (S.image dual) (O.image dualN) = Phi S O := by
  refine le_antisymm ?_ (phi_le_dual hO)
  have hO' : ∀ o ∈ O.image dualN, norm o = o := by
    intro o ho
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ho
    exact norm_norm' _
  have h := phi_le_dual (S := S.image dual) hO'
  have e1 : (S.image dual).image dual = S := by
    rw [Finset.image_image, show (dual ∘ dual : BF m → BF m) = id from funext dual_dual,
      Finset.image_id]
  have e2 : (O.image dualN).image dualN = O := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := O)]
    refine Finset.image_congr ?_
    intro o ho
    simp only [Function.comp, dualN_dualN, id]
    exact hO o ho
  rwa [e1, e2] at h

theorem outClasses_norm {k w : ℕ} (F : (Fin (k * w) → Bool) → Fin (k * w) → Bool) :
    ∀ o ∈ outClasses F, norm o = o := by
  intro o ho
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ho
  exact norm_norm' _

/-- **Duality invariance of `Φ` for sorters.** -/
theorem phi_dualSort {n w : ℕ} (S : Finset (BF (n * w)))
    (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool) :
    Phi (S.image dual) (outClasses (dualSort F)) = Phi S (outClasses F) := by
  rw [outClasses_dualSort]
  exact phi_dual_eq (outClasses_norm F)

theorem wires_dualSort {n w : ℕ} {S : Finset (BF (n * w))}
    {F : (Fin (n * w) → Bool) → Fin (n * w) → Bool}
    (hW : ∀ p, IsWire S (fun z => F z p)) :
    ∀ p, IsWire (S.image dual) (fun z => dualSort F z p) := by
  intro p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  rw [dualSort_wire F i j]
  exact isWire_dual (hW _)

/-- `Φ` bounds are dual-closed: the dual family and dual sorter satisfy the same hypotheses. -/
theorem phiBound_dual {n w B : ℕ} (hB : PhiBound n w B) (S : Finset (BF (n * w)))
    (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool) (hF : IsSort F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : B ≤ Phi (S.image dual) (outClasses (dualSort F)) :=
  hB _ _ hF.dualSort (sl_dual hS) (wires_dualSort hW)

/-! ### Two-sided lemma K -/

/-- Rank loss of the key-zero restriction on side `c`: `false` is the family `S` with sorter `F`
(key set to `0^w`); `true` is the dual family `S.image dual` with the dual sorter `dualSort F`,
i.e. (up to complementing the remaining coordinates, a linear automorphism preserving the base
space) the restriction of `S` that sets the key `σ.symm last` to `1^w`. -/
noncomputable def rlSide (n w : ℕ) (c : Bool) (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (BF ((n + 1) * w)))
    (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool) : ℕ :=
  if c then rlNo n w σ (S.image dual) (dualSort F) else rlNo n w σ S F

/-- **OPEN (lemma K, both sides).**  For every straight-line family containing the outputs of an
`(n+1)`-key sorter (`n ≥ 2`) there are a key permutation `σ` (zeroed key `σ.symm last`) and a side
`c` (key fixed to `0^w` for `c = false`, to `1^w` for `c = true`, see `rlSide`) with rank loss
`≥ 4w - K`.  The data (`data/keyfix/PHIK_ZERO.md`) refute the one-sided `PhiLemmaK 3` and are
consistent with this one for `K = 3`. -/
def PhiLemmaK2 (K : ℕ) : Prop :=
  ∀ (n w : ℕ), 2 ≤ n → 1 ≤ w →
    ∀ (S : Finset (BF ((n + 1) * w))) (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
      IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
        ∃ (σ : Equiv.Perm (Fin (n + 1))) (c : Bool), 4 * w - K ≤ rlSide n w c σ S F

/-- Sanity: the one-sided lemma implies the two-sided one. -/
theorem phiLemmaK2_of_K {K : ℕ} (h : PhiLemmaK K) : PhiLemmaK2 K := by
  intro n w hn hw S F hF hS hW
  obtain ⟨σ, hσ⟩ := h n w hn hw S F hF hS hW
  exact ⟨σ, false, by simpa [rlSide] using hσ⟩

/-- One restriction step, side `0` (any family): `B + w + rlNo ≤ Φ`. -/
theorem phi_step_core {n w B : ℕ} (hn : 2 ≤ n) (hB : PhiBound n w B)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    {S : Finset (BF ((n + 1) * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (σ : Equiv.Perm (Fin (n + 1))) :
    B + w + rlNo n w σ S F ≤ Phi S (outClasses F) := by
  have h1 := phi_restrict (by omega) hF σ hW
  have hF' := hF.perm σ
  have hS' := sl_cmp (psi n w σ) (psi_atom n w σ) hS
  have hW' : ∀ p, IsWire (S.image (precomp (psi n w σ)))
      (fun z => dropMin (fun x => F (permInp σ x)) z p) := by
    intro p
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    rw [show (fun z => dropMin (fun x => F (permInp σ x)) z (pos i l)) =
      precomp (psi n w σ) (fun z => F z (pos i.succ l)) from dropMin_pos _ i l]
    exact isWire_cmp _ (psi_atom n w σ) (hW _)
  have h2 := hB _ _ hF'.dropMin hS' hW'
  omega

/-- **Conditional.**  Two-sided lemma K gives the per-key step `B ↦ B + (5w - K)`. -/
theorem phiBound_step2 {K : ℕ} (hK : PhiLemmaK2 K) {n w B : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    (hB : PhiBound n w B) : PhiBound (n + 1) w (B + (5 * w - K)) := by
  intro S F hF hS hW
  obtain ⟨σ, c, hσ⟩ := hK n w hn hw S F hF hS hW
  cases c
  · have := phi_step_core hn hB hF hS hW σ
    simp only [rlSide, Bool.false_eq_true, ite_false] at hσ
    omega
  · have := phi_step_core hn hB hF.dualSort (sl_dual hS) (wires_dualSort hW) σ
    rw [phi_dualSort] at this
    simp only [rlSide, ite_true] at hσ
    omega

theorem phiBound_of_two2 {K : ℕ} (hK : PhiLemmaK2 K) {w B2 : ℕ} (hw : 1 ≤ w)
    (h : PhiBound 2 w B2) : ∀ k : ℕ, PhiBound (2 + k) w (B2 + k * (5 * w - K))
  | 0 => by simpa using h
  | k + 1 => by
    have := phiBound_step2 hK (n := 2 + k) (by omega) hw (phiBound_of_two2 hK hw h k)
    rwa [show B2 + k * (5 * w - K) + (5 * w - K) = B2 + (k + 1) * (5 * w - K) by ring] at this

/-- **Conditional theorem** (on `PhiLemmaK2 K`, `PhiBase2`): for all `n ≥ 2`, `w ≥ 1`, every
straight-line family containing the outputs of an `n`-key sorter has at least
`(4w - 2) + (n - 2) * (5w - K)` non-trivial classes. -/
theorem sortFamBound_of_phi2 {K : ℕ} (hK : PhiLemmaK2 K) (hB : PhiBase2) {n w : ℕ} (hn : 2 ≤ n)
    (hw : 1 ≤ w) : SortFamBound n w ((4 * w - 2) + (n - 2) * (5 * w - K)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have h := phiBound_of_two2 hK hw (hB w hw) k
  intro S F hF hS hW
  rw [Nat.add_sub_cancel_left]
  exact (h S F hF hS hW).trans (phi_le_N S _)

/-- CONDITIONAL on `PhiLemmaK2 K`, `PhiBase2`: strict separation for `K ≤ w + 2`. -/
theorem strictSeparation_of_phi2 {K : ℕ} (hK : PhiLemmaK2 K) (hB : PhiBase2) {n w : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hKw : K ≤ w + 2) : StrictSeparation n w := by
  refine strictSeparation_of_sortFamBound hn hw (sortFamBound_of_phi2 hK hB hn hw) ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have h1 : 4 * w - 2 ≤ 5 * w - K := by omega
  have h2 : (2 + k - 1) * (4 * w - 3) + (2 + k - 2) = (4 * w - 3) + k * (4 * w - 2) := by
    rw [show 2 + k - 1 = 1 + k by omega, show 2 + k - 2 = k by omega, Nat.add_mul, one_mul,
      show 4 * w - 2 = (4 * w - 3) + 1 by omega, Nat.mul_add, mul_one]; ring
  rw [h2, show 2 + k - 2 = k by omega]
  have := Nat.mul_le_mul_left k h1
  omega

/-- CONDITIONAL instance `K = 3` (consistent with the data): all `n ≥ 2`, `w ≥ 1`. -/
theorem strictSeparation_of_phi2_three (hK : PhiLemmaK2 3) (hB : PhiBase2) {n w : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) : StrictSeparation n w :=
  strictSeparation_of_phi2 hK hB hn hw (by omega)

end SortVsCheck
