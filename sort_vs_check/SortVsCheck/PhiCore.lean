module

public import SortVsCheck.TwoKey
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# The measure `Φ`: generic definitions and the two abstract lemmas

Everything here is about Boolean functions on an `m`-bit cube and a family `S` of them together
with a set `O` of *output classes* (functions normalised by `norm`, i.e. classes up to complement).
There is no sorting and no key structure in this file; it can be reused for any other axis.

View `f : BF m` as the vector `zv f` over `ZMod 2` (`1` where `f` is true).  Let
`base m = span (1, the m coordinate functions)` and

* `outIn S O`  = the non-trivial classes of `S` that lie in `O`,
* `nonOut S O` = the non-trivial classes of `S` that do not lie in `O`,
* `usp S O`    = `span (base ∪ zv '' nonOut S O)`,
* `phiRank S O = dim (usp S O) - dim (base m)`   (`≤ |nonOut S O|`),
* `Phi S O = |outIn S O| + phiRank S O`.

Results:

* `phi_le_N`: `Phi S O ≤ N S` (no hypotheses).
* `finrank_baseSp`: `dim (base m) = m + 1`.
* `phi_restrict_abs`: under a substitution `ψ` with atomic coordinates, `Phi S O` dominates
  `Phi (S.image (precomp ψ)) O'` plus the number of dying output classes `D` plus the rank loss
  `rankLoss` (kernel of the induced linear map on `usp S O`, minus the dying coordinates).
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

/-- Real-valued (over `ZMod 2`) functions on the `m`-bit cube. -/
abbrev PV (m : ℕ) := (Fin m → Bool) → ZMod 2

/-- A Boolean function as a vector over `ZMod 2`. -/
def zv {m : ℕ} (f : BF m) : PV m := fun x => if f x = true then 1 else 0

/-- Generators of the base space: the constant `1` and the `m` coordinate functions. -/
def baseSet (m : ℕ) : Set (PV m) := insert 1 (Set.range fun p : Fin m => zv (fun x => x p))

/-- The base space `span (1, inputs)`. -/
def baseSp (m : ℕ) : Submodule (ZMod 2) (PV m) := Submodule.span (ZMod 2) (baseSet m)

/-- Non-trivial classes of `S` that are output classes. -/
noncomputable def outIn {m : ℕ} (S O : Finset (BF m)) : Finset (BF m) :=
  (S.image norm).filter fun f => ¬Triv f ∧ f ∈ O

/-- Non-trivial classes of `S` that are not output classes. -/
noncomputable def nonOut {m : ℕ} (S O : Finset (BF m)) : Finset (BF m) :=
  (S.image norm).filter fun f => ¬Triv f ∧ f ∉ O

/-- `span (base ∪ non-output classes of S)`. -/
noncomputable def usp {m : ℕ} (S O : Finset (BF m)) : Submodule (ZMod 2) (PV m) :=
  Submodule.span (ZMod 2) (baseSet m ∪ zv '' (nonOut S O : Set (BF m)))

/-- Rank of the non-output part modulo the base. -/
noncomputable def phiRank {m : ℕ} (S O : Finset (BF m)) : ℕ :=
  Module.finrank (ZMod 2) (usp S O) - Module.finrank (ZMod 2) (baseSp m)

/-- **The measure `Φ(S, O)`**: the number of non-trivial classes of `S` that are output classes,
plus the rank of the non-output classes of `S` modulo `span (inputs, 1)`. -/
noncomputable def Phi {m : ℕ} (S O : Finset (BF m)) : ℕ :=
  (outIn S O).card + phiRank S O

/-! ### Basic facts -/

theorem zv_not {m : ℕ} (f : BF m) : zv (fun x => !f x) = 1 + zv f := by
  funext x
  by_cases h : f x = true
  · simp [zv, h]; decide
  · simp [zv, h]

theorem zv_norm {m : ℕ} (f : BF m) : zv (norm f) = zv f ∨ zv (norm f) = 1 + zv f := by
  rcases norm_cases f with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, zv_not])

theorem one_mem_baseSp (m : ℕ) : (1 : PV m) ∈ baseSp m :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem input_mem_baseSp {m : ℕ} (p : Fin m) : zv (fun x : Fin m → Bool => x p) ∈ baseSp m :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨p, rfl⟩)

theorem zv_const_mem {m : ℕ} (b : Bool) : zv (fun _ : Fin m → Bool => b) ∈ baseSp m := by
  cases b
  · have : zv (fun _ : Fin m → Bool => false) = 0 := by funext x; simp [zv]
    rw [this]; exact Submodule.zero_mem _
  · have : zv (fun _ : Fin m → Bool => true) = 1 := by funext x; simp [zv]
    rw [this]; exact one_mem_baseSp m

theorem zv_atom_mem {m : ℕ} {f : BF m} (h : Atom f) : zv f ∈ baseSp m := by
  rcases h with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · exact zv_const_mem b
  · exact input_mem_baseSp i

theorem baseSp_le_usp {m : ℕ} (S O : Finset (BF m)) : baseSp m ≤ usp S O :=
  Submodule.span_mono Set.subset_union_left

theorem zv_nonOut_mem {m : ℕ} {S O : Finset (BF m)} {f : BF m} (h : f ∈ nonOut S O) :
    zv f ∈ usp S O :=
  Submodule.subset_span (Or.inr ⟨f, h, rfl⟩)

theorem one_mem_usp {m : ℕ} (S O : Finset (BF m)) : (1 : PV m) ∈ usp S O :=
  baseSp_le_usp S O (one_mem_baseSp m)

/-- `zv f` lies in `usp` whenever the normalised class of `f` is a non-output class. -/
theorem zv_mem_usp_of_norm {m : ℕ} {S O : Finset (BF m)} {f : BF m} (h : norm f ∈ nonOut S O) :
    zv f ∈ usp S O := by
  have h1 := zv_nonOut_mem h
  have h2 := one_mem_usp S O
  rcases zv_norm f with e | e
  · rw [← e]; exact h1
  · have : zv f = zv (norm f) - 1 := by rw [e]; ring
    rw [this]; exact Submodule.sub_mem _ h1 h2

/-! ### `Φ ≤ N` -/

theorem phiRank_le_card {m : ℕ} (S O : Finset (BF m)) : phiRank S O ≤ (nonOut S O).card := by
  unfold phiRank
  have hsplit : usp S O = baseSp m ⊔ Submodule.span (ZMod 2) (zv '' (nonOut S O : Set (BF m))) :=
    Submodule.span_union _ _
  have h1 : Module.finrank (ZMod 2) (usp S O) ≤ Module.finrank (ZMod 2) (baseSp m) +
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (zv '' (nonOut S O : Set (BF m)))) := by
    have := Submodule.finrank_add_le_finrank_add_finrank (K := ZMod 2) (V := PV m) (baseSp m)
      (Submodule.span (ZMod 2) (zv '' (nonOut S O : Set (BF m))))
    rwa [← hsplit] at this
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (zv '' (nonOut S O : Set (BF m)))) ≤
      (nonOut S O).card := by
    have : (zv '' (nonOut S O : Set (BF m))) = ((nonOut S O).image zv : Finset (PV m)) := by
      simp
    rw [this]
    exact (finrank_span_finset_le_card ((nonOut S O).image zv)).trans Finset.card_image_le
  omega

theorem card_outIn_add_nonOut {m : ℕ} (S O : Finset (BF m)) :
    (outIn S O).card + (nonOut S O).card = N S := by
  unfold outIn nonOut N
  have := Finset.card_filter_add_card_filter_not (s := (S.image norm).filter fun f => ¬Triv f)
    (fun f => f ∈ O)
  rw [Finset.filter_filter, Finset.filter_filter] at this
  rw [← this]

/-- **`Φ ≤ N`**: the measure never exceeds the number of non-trivial classes of the family. -/
theorem phi_le_N {m : ℕ} (S O : Finset (BF m)) : Phi S O ≤ N S := by
  have := phiRank_le_card S O
  have h2 := card_outIn_add_nonOut S O
  unfold Phi; omega

/-- `Φ` depends on `O` only through its non-trivial members. -/
theorem phi_congr {m : ℕ} (S : Finset (BF m)) {O O' : Finset (BF m)}
    (h : ∀ a, ¬Triv a → (a ∈ O ↔ a ∈ O')) : Phi S O = Phi S O' := by
  have e1 : outIn S O = outIn S O' := by
    unfold outIn; apply Finset.filter_congr; intro a _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h a h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h a h1).2 h2⟩
  have e2 : nonOut S O = nonOut S O' := by
    unfold nonOut; apply Finset.filter_congr; intro a _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((h a h1).2 h3)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((h a h1).1 h3)⟩
  unfold Phi phiRank usp
  rw [e1, e2]

/-! ### The base space has dimension `m + 1` -/

theorem baseSet_eq_range (m : ℕ) :
    baseSet m = Set.range (fun i : Option (Fin m) =>
      match i with | none => (1 : PV m) | some p => zv (fun x : Fin m → Bool => x p)) := by
  ext v
  constructor
  · rintro (rfl | ⟨p, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some p, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

theorem baseGens_linearIndependent (m : ℕ) :
    LinearIndependent (ZMod 2) (fun i : Option (Fin m) =>
      match i with | none => (1 : PV m) | some p => zv (fun x : Fin m → Bool => x p)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg (fun _ => false)
  simp [Fintype.sum_option, Finset.sum_apply, zv] at h0
  have hn : g none = 0 := h0
  intro i
  cases i with
  | none => exact hn
  | some p =>
    have h1 := congrFun hg (fun q => decide (q = p))
    simp [Fintype.sum_option, Finset.sum_apply, zv, hn] at h1
    exact h1

theorem finrank_baseSp (m : ℕ) : Module.finrank (ZMod 2) (baseSp m) = m + 1 := by
  unfold baseSp
  rw [baseSet_eq_range, finrank_span_eq_card (baseGens_linearIndependent m)]
  simp

/-! ### Restriction along a substitution -/

section Restrict

variable {m m' : ℕ} (ψ : (Fin m' → Bool) → (Fin m → Bool))

/-- The linear map `g ↦ g ∘ ψ` induced by a substitution. -/
def Lψ : PV m →ₗ[ZMod 2] PV m' := LinearMap.funLeft (ZMod 2) (ZMod 2) ψ

theorem Lψ_zv (f : BF m) : Lψ ψ (zv f) = zv (precomp ψ f) := by
  funext z; rfl

theorem Lψ_one : Lψ ψ (1 : PV m) = 1 := by
  funext z; simp [Lψ, LinearMap.funLeft_apply]

theorem finrank_map_add_finrank_inf_ker
    (f : PV m →ₗ[ZMod 2] PV m') (p : Submodule (ZMod 2) (PV m)) :
    Module.finrank (ZMod 2) (p.map f) +
      Module.finrank (ZMod 2) (p ⊓ LinearMap.ker f : Submodule (ZMod 2) (PV m)) =
      Module.finrank (ZMod 2) p := by
  have key := LinearMap.rank_map_add_rank_inf_ker f p
  have h1 : FiniteDimensional (ZMod 2) (p.map f) := inferInstance
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at key
  exact_mod_cast key

/-- Dimension of the kernel of the induced map on a subspace. -/
noncomputable def kerOn (U : Submodule (ZMod 2) (PV m)) : ℕ :=
  Module.finrank (ZMod 2) (U ⊓ LinearMap.ker (Lψ ψ) : Submodule (ZMod 2) (PV m))

/-- **Rank loss** of the non-output part under `ψ`: the kernel of the induced linear map on
`usp S O`, beyond the `m - m'` input coordinates that are killed (or identified) by `ψ`. -/
noncomputable def rankLoss (S O : Finset (BF m)) : ℕ := kerOn ψ (usp S O) - (m - m')

theorem map_baseSp (hψ : ∀ p, Atom (fun z => ψ z p))
    (hsurj : ∀ q : Fin m', ∃ p : Fin m, ∀ z, ψ z p = z q) :
    (baseSp m).map (Lψ ψ) = baseSp m' := by
  apply le_antisymm
  · unfold baseSp
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with rfl | ⟨p, rfl⟩
    · rw [Lψ_one]; exact one_mem_baseSp m'
    · rw [Lψ_zv]; exact zv_atom_mem (hψ p)
  · unfold baseSp
    rw [Submodule.span_le]
    rintro v (rfl | ⟨q, rfl⟩)
    · exact ⟨1, one_mem_baseSp m, Lψ_one ψ⟩
    · obtain ⟨p, hp⟩ := hsurj q
      refine ⟨zv (fun x : Fin m → Bool => x p), input_mem_baseSp p, ?_⟩
      rw [Lψ_zv]
      congr 1
      funext z
      exact hp z

theorem kerOn_base (hψ : ∀ p, Atom (fun z => ψ z p))
    (hsurj : ∀ q : Fin m', ∃ p : Fin m, ∀ z, ψ z p = z q) :
    kerOn ψ (baseSp m) + m' = m := by
  have h := finrank_map_add_finrank_inf_ker (Lψ ψ) (baseSp m)
  rw [map_baseSp ψ hψ hsurj, finrank_baseSp, finrank_baseSp] at h
  unfold kerOn
  omega

theorem kerOn_mono {U V : Submodule (ZMod 2) (PV m)} (h : U ≤ V) : kerOn ψ U ≤ kerOn ψ V :=
  Submodule.finrank_mono (inf_le_inf_right _ h)

/-- Counting part: dying output classes. -/
theorem outIn_restrict {S O : Finset (BF m)} {O' : Finset (BF m')} (D : Finset (BF m))
    (hψ : ∀ p, Atom (fun z => ψ z p))
    (hO1 : ∀ a ∈ O', ∃ o ∈ O, norm (precomp ψ o) = a)
    (hOS : ∀ o ∈ O, ¬Triv o → o ∈ S.image norm)
    (hD : ∀ d ∈ D, d ∈ O ∧ ¬Triv d ∧ Triv (precomp ψ d)) :
    (outIn (S.image (precomp ψ)) O').card + D.card ≤ (outIn S O).card := by
  set A := outIn S O with hA
  have hAm : ∀ o ∈ O, ¬Triv o → o ∈ A := fun o ho hT => by
    simp only [hA, outIn, Finset.mem_filter]; exact ⟨hOS o ho hT, hT, ho⟩
  have hsub : outIn (S.image (precomp ψ)) O' ⊆
      (A.filter fun o => ¬Triv (precomp ψ o)).image (fun o => norm (precomp ψ o)) := by
    intro a ha
    simp only [outIn, Finset.mem_filter] at ha
    obtain ⟨_, haT, haO⟩ := ha
    obtain ⟨o, ho, rfl⟩ := hO1 a haO
    have h1 : ¬Triv (precomp ψ o) := fun h => haT (triv_norm.2 h)
    have h2 : ¬Triv o := fun h => h1 (triv_cmp ψ hψ h)
    exact Finset.mem_image.2 ⟨o, Finset.mem_filter.2 ⟨hAm o ho h2, h1⟩, rfl⟩
  have hDsub : D ⊆ A.filter fun o => Triv (precomp ψ o) := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hD d hd
    exact Finset.mem_filter.2 ⟨hAm d h1 h2, h3⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := Finset.card_le_card hDsub
  have h3 := Finset.card_filter_add_card_filter_not (s := A) (fun o => Triv (precomp ψ o))
  omega

/-- Rank part. -/
theorem usp_restrict_le {S O : Finset (BF m)} {O' : Finset (BF m')}
    (hψ : ∀ p, Atom (fun z => ψ z p))
    (hsurj : ∀ q : Fin m', ∃ p : Fin m, ∀ z, ψ z p = z q)
    (hO2 : ∀ o ∈ O, Triv (precomp ψ o) ∨ norm (precomp ψ o) ∈ O') :
    usp (S.image (precomp ψ)) O' ≤ (usp S O).map (Lψ ψ) := by
  unfold usp
  rw [Submodule.span_le]
  rintro v (hv | ⟨c, hc, rfl⟩)
  · have h1 : v ∈ baseSp m' := Submodule.subset_span hv
    rw [← map_baseSp ψ hψ hsurj] at h1
    exact Submodule.map_mono (baseSp_le_usp S O) h1
  · rw [Finset.mem_coe] at hc
    simp only [nonOut, Finset.mem_filter, Finset.mem_image] at hc
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hcT, hcO⟩ := hc
    have hnf : norm f ∈ nonOut S O := by
      simp only [nonOut, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨f, hf, rfl⟩, ?_, ?_⟩
      · intro h
        exact hcT (triv_norm.2 (triv_cmp ψ hψ (triv_norm.1 h)))
      · intro ho
        rcases hO2 _ ho with h | h
        · exact hcT (by rw [← norm_cmp_norm ψ f]; exact triv_norm.2 h)
        · exact hcO (by rw [← norm_cmp_norm ψ f]; exact h)
    have hzf := zv_mem_usp_of_norm hnf
    rw [SetLike.mem_coe, Submodule.mem_map]
    rcases zv_norm (precomp ψ f) with e | e
    · exact ⟨zv f, hzf, by rw [Lψ_zv, e]⟩
    · exact ⟨1 + zv f, Submodule.add_mem _ (one_mem_usp S O) hzf, by
        rw [map_add, Lψ_one, Lψ_zv, e]⟩

/-- **Abstract restriction inequality.**  `ψ` is a substitution whose coordinates are atoms and
which hits every coordinate of the smaller cube; `O'` is exactly the set of images of `O` that stay
non-trivial (`hO1`, `hO2`); every non-trivial output class is a member of `S` (`hOS`); `D` is a set
of output classes that die (become trivial).  Then
`Φ(S|ψ, O') + |D| + rankLoss ≤ Φ(S, O)`. -/
theorem phi_restrict_abs {S O : Finset (BF m)} {O' : Finset (BF m')} (D : Finset (BF m))
    (hψ : ∀ p, Atom (fun z => ψ z p))
    (hsurj : ∀ q : Fin m', ∃ p : Fin m, ∀ z, ψ z p = z q)
    (hO1 : ∀ a ∈ O', ∃ o ∈ O, norm (precomp ψ o) = a)
    (hO2 : ∀ o ∈ O, Triv (precomp ψ o) ∨ norm (precomp ψ o) ∈ O')
    (hOS : ∀ o ∈ O, ¬Triv o → o ∈ S.image norm)
    (hD : ∀ d ∈ D, d ∈ O ∧ ¬Triv d ∧ Triv (precomp ψ d)) :
    Phi (S.image (precomp ψ)) O' + D.card + rankLoss ψ S O ≤ Phi S O := by
  have hc := outIn_restrict ψ D hψ hO1 hOS hD
  have hle := Submodule.finrank_mono (usp_restrict_le (S := S) ψ hψ hsurj hO2)
  have hrn := finrank_map_add_finrank_inf_ker (Lψ ψ) (usp S O)
  have hkb := kerOn_base ψ hψ hsurj
  have hkm := kerOn_mono ψ (baseSp_le_usp S O)
  have hb1 := finrank_baseSp m
  have hb2 := finrank_baseSp m'
  have hU1 : Module.finrank (ZMod 2) (baseSp m) ≤ Module.finrank (ZMod 2) (usp S O) :=
    Submodule.finrank_mono (baseSp_le_usp S O)
  have hU2 : Module.finrank (ZMod 2) (baseSp m') ≤ Module.finrank (ZMod 2) (usp (S.image (precomp ψ)) O') :=
    Submodule.finrank_mono (baseSp_le_usp _ _)
  unfold Phi phiRank rankLoss
  unfold kerOn at hkb hkm ⊢
  omega

end Restrict

end SortVsCheck
