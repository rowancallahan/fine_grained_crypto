module

public import SortVsCheck.PhiCore
public import SortVsCheck.KeyZero

/-!
# `Φ` for sorters: the key-zero restriction, and a conditional per-key step

`PhiCore` defines `Phi S O` for an arbitrary family `S` and class set `O`.  Here `O` is the set of
output classes of a sorter, and the substitution is the key-zero restriction of `sl_key_zero`,
precomposed with a permutation of the keys (so that any key, not only the last, can be the zeroed
one).

**Proved (no hypotheses beyond the sorter and a family containing its outputs):**

* `phi_le_N` (in `PhiCore`): `Phi S O ≤ N S`.
* `phi_restrict`: for `n ≥ 1`, a sorter `F` of `n + 1` keys, any key permutation `σ` and any family
  `S` whose wires include the outputs,
  `Phi (S|ρ_σ) (out (dropMin (F∘σ))) + w + rlNo n w σ S F ≤ Phi S (out F)`.
  Here `ρ_σ` zeroes the key `σ.symm (last)`, `rlNo = kerOn - w` is the rank loss of the non-output
  part (dimension of the kernel of `g ↦ g ∘ ρ_σ` on `span (inputs, 1, non-output classes)`, minus
  the `w` dying input coordinates).

**Open (named Props):**

* `PhiLemmaK K` (OPEN): some key has rank loss `≥ 4w - K`.
* `PhiBase2` (OPEN): `Phi ≥ 4w - 2` for two keys.

**Conditional:** `phiBound_step`, `phiBound_of_two`, `sortFamBound_of_phi`.
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

/-! ### Output classes and key permutations -/

/-- The set of output classes (up to complement) of a function `F` with `k * w` outputs. -/
noncomputable def outClasses {k w : ℕ}
    (F : (Fin (k * w) → Bool) → Fin (k * w) → Bool) : Finset (BF (k * w)) :=
  Finset.univ.image fun p => norm (fun z => F z p)

/-- The coordinate permutation induced by a permutation of the keys. -/
def keyIdx {k : ℕ} (σ : Equiv.Perm (Fin k)) (w : ℕ) (p : Fin (k * w)) : Fin (k * w) :=
  pos (σ (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

theorem keyIdx_pos {k w : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) (l : Fin w) :
    keyIdx σ w (pos i l) = pos (σ i) l := by
  simp [keyIdx, pos_eq]

/-- Permute the keys of an input: key `i` of the result is key `σ i` of `x`. -/
def permInp {k w : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin (k * w) → Bool) : Fin (k * w) → Bool :=
  fun p => x (keyIdx σ w p)

theorem key_permInp {k w : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin (k * w) → Bool) (i : Fin k) :
    key (permInp σ x) i = key x (σ i) := by
  funext l; simp [key, permInp, keyIdx_pos]

theorem IsSort.perm {k w : ℕ} {F : (Fin (k * w) → Bool) → Fin (k * w) → Bool} (hF : IsSort F)
    (σ : Equiv.Perm (Fin k)) : IsSort (fun x => F (permInp σ x)) := by
  intro x
  obtain ⟨⟨π, hπ⟩, hs⟩ := hF (permInp σ x)
  refine ⟨⟨π.trans σ, fun i => ?_⟩, hs⟩
  rw [hπ i, key_permInp]
  rfl

/-- The substitution: the last key is `0`, after permuting the keys by `σ`. -/
def psi (n w : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n * w) → Bool) :
    Fin ((n + 1) * w) → Bool :=
  permInp σ (embK n w z)

theorem psi_atom (n w : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (p : Fin ((n + 1) * w)) :
    Atom (fun z => psi n w σ z p) :=
  embK_atom n w (keyIdx σ w p)

theorem psi_surj (n w : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (q : Fin (n * w)) :
    ∃ p : Fin ((n + 1) * w), ∀ z, psi n w σ z p = z q := by
  obtain ⟨i, l, rfl⟩ := pos_surjective q
  refine ⟨pos (σ.symm i.castSucc) l, fun z => ?_⟩
  show embK n w z (keyIdx σ w (pos (σ.symm i.castSucc) l)) = z (pos i l)
  rw [keyIdx_pos, Equiv.apply_symm_apply, embK_cast]

/-- **Rank loss** of the non-output part under the key-zero restriction along `σ`:
`dim ker (g ↦ g ∘ ψ_σ |_U) - w` for `U = span (inputs, 1, non-output classes)`. -/
noncomputable def rlNo (n w : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (BF ((n + 1) * w))) (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool) :
    ℕ :=
  rankLoss (psi n w σ) S (outClasses F)

theorem rlNo_eq (n w : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (S : Finset (BF ((n + 1) * w)))
    (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool) :
    rlNo n w σ S F = kerOn (psi n w σ) (usp S (outClasses F)) - w := by
  unfold rlNo rankLoss
  have : (n + 1) * w - n * w = w := by rw [Nat.succ_mul]; omega
  rw [this]

/-! ### The outputs of the smallest key -/

section Zero

variable {n w : ℕ} {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool}

theorem out_zero_nontriv (hn : 1 ≤ n) (hF : IsSort F) (j : Fin w) :
    ¬Triv (fun z => F z (pos (0 : Fin (n + 1)) j)) := by
  have hi0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hZ : F (fun _ => false) (pos 0 j) = false :=
    hF.bit_zero_of_one _ j.isLt 0 0 (fun k _ => rfl) hi0
  have hO : F (fun _ => true) (pos 0 j) = true := hF.all_true _ j (fun i => rfl) 0
  intro hT
  rcases hT with ⟨b, hb⟩ | ⟨k, b, hb⟩
  · have h1 : F (fun _ => false) (pos 0 j) = b := congrFun hb (fun _ => false)
    have h2 : F (fun _ => true) (pos 0 j) = b := congrFun hb (fun _ => true)
    rw [hZ] at h1; rw [hO] at h2; rw [← h1] at h2; exact Bool.noConfusion h2
  · obtain ⟨i, l, rfl⟩ := pos_surjective k
    obtain ⟨a, ha⟩ := exists_ne i
    let Pa : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l', p ≠ pos a l')
    have hPa0 : F Pa (pos 0 j) = false :=
      hF.bit_zero_of_one _ j.isLt a 0 (fun k _ => by simp [key, Pa]) hi0
    have hPai : Pa (pos i l) = true := by
      simp only [Pa, decide_eq_true_eq]
      intro l' h
      exact ha (pos_injective h).1.symm
    have h1 : F (fun _ => false) (pos 0 j) = xor b false :=
      congrFun hb (fun _ => false)
    have h2 : F Pa (pos 0 j) = xor b (Pa (pos i l)) := congrFun hb Pa
    rw [hZ] at h1
    rw [hPa0, hPai] at h2
    clear hb hPa0 hPai hZ hO
    revert h1 h2
    cases b <;> decide

/-- Strict order: a point where bit `j` of the smallest output key is `0` and bit `j'` is `1`. -/
theorem out_zero_lt (_hn : 1 ≤ n) (hF : IsSort F) {j j' : Fin w} (hjj : (j : ℕ) < j') :
    ∃ P, F P (pos (0 : Fin (n + 1)) j) = false ∧ F P (pos (0 : Fin (n + 1)) j') = true := by
  let P : Fin ((n + 1) * w) → Bool :=
    ofKeys (fun i l => if i = 0 then decide (l = j') else true)
  have hkey : ∀ t : Fin (n + 1), key P t = fun l => if t = 0 then decide (l = j') else true := by
    intro t; simp [P]
  have hw : (j' : ℕ) < w := j'.isLt
  -- Zp J holds for the smallest key of P when J < j'
  have hzero : ∀ J : ℕ, J < j' → Zp J (key P 0) := by
    intro J hJ k hk
    rw [hkey]
    have : k ≠ j' := fun e => by rw [e] at hk; omega
    simp [this]
  have hzp : ∀ J : ℕ, J < j' → Zp J (key (F P) 0) := by
    intro J hJ
    have := (hF.zp_iff_rank P (j := J) (by omega) 0).2 (by
      refine Finset.card_pos.2 ⟨0, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hzero J hJ)
    exact this
  have hj : F P (pos 0 j) = false := hzp j hjj j le_rfl
  refine ⟨P, hj, ?_⟩
  -- not Zp j' for any key of P
  have hnz : ∀ t : Fin (n + 1), ¬ Zp j' (key P t) := by
    intro t h
    by_cases ht : t = 0
    · have := h j' le_rfl
      rw [hkey] at this
      simp [ht] at this
    · have := h ⟨0, by omega⟩ (by simp)
      rw [hkey] at this
      simp [ht] at this
  have hnF : ¬ Zp j' (key (F P) 0) := by
    intro h
    have := (hF.zp_iff_rank P (j := j') hw 0).1 h
    have hc : (Finset.univ.filter fun t : Fin (n + 1) => Zp j' (key P t)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; exact hnz t
    rw [hc] at this
    omega
  unfold Zp at hnF
  push Not at hnF
  obtain ⟨k, hk, hkb⟩ := hnF
  have hkj : k = j' := by
    apply Fin.ext
    by_contra hne
    have hlt : (k : ℕ) < j' := by omega
    have := hzp (k : ℕ) hlt k le_rfl
    exact hkb this
  subst hkj
  simpa [key] using hkb

theorem out_zero_distinct (hn : 1 ≤ n) (hF : IsSort F) {j j' : Fin w} (h : j ≠ j') :
    norm (fun z => F z (pos (0 : Fin (n + 1)) j)) ≠ norm (fun z => F z (pos (0 : Fin (n + 1)) j')) := by
  have hi0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
  have hZ : ∀ j : Fin w, F (fun _ => false) (pos (0 : Fin (n + 1)) j) = false := fun j =>
    hF.bit_zero_of_one _ j.isLt 0 0 (fun k _ => rfl) hi0
  intro he
  have key : ∀ a b : Fin w, (a : ℕ) < b →
      norm (fun z => F z (pos (0 : Fin (n + 1)) a)) = norm (fun z => F z (pos (0 : Fin (n + 1)) b)) →
      False := by
    intro a b hab he'
    obtain ⟨P, h1, h2⟩ := out_zero_lt hn hF hab
    rcases norm_eq_cases he' with e | e
    · have := congrFun e P
      rw [h1, h2] at this; exact Bool.noConfusion this
    · have := congrFun e (fun _ => false)
      rw [hZ a, hZ b] at this; exact Bool.noConfusion this
  rcases lt_trichotomy (j : ℕ) j' with hlt | heq | hgt
  · exact key j j' hlt he
  · exact h (Fin.ext heq)
  · exact key j' j hgt he.symm

end Zero

/-! ### The restriction inequality -/

theorem triv_precomp_norm {m m' : ℕ} (ψ : (Fin m' → Bool) → (Fin m → Bool)) (f : BF m) :
    Triv (precomp ψ (norm f)) ↔ Triv (precomp ψ f) := by
  rw [← triv_norm, norm_cmp_norm, triv_norm]

theorem phi_restrict {n w : ℕ} (hn : 1 ≤ n)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    (σ : Equiv.Perm (Fin (n + 1))) {S : Finset (BF ((n + 1) * w))}
    (hW : ∀ p, IsWire S (fun z => F z p)) :
    Phi (S.image (precomp (psi n w σ))) (outClasses (dropMin (fun x => F (permInp σ x)))) + w +
        rlNo n w σ S F ≤ Phi S (outClasses F) := by
  have hi0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
  -- the dying classes
  have hconst : ∀ j : Fin w, precomp (psi n w σ) (fun z => F z (pos (0 : Fin (n + 1)) j)) =
      fun _ => false := by
    intro j; funext z
    change F (permInp σ (embK n w z)) (pos 0 j) = false
    refine hF.bit_zero_of_one _ j.isLt (σ.symm (Fin.last n)) 0 ?_ hi0
    intro k _
    have := congrFun (key_permInp σ (embK n w z) (σ.symm (Fin.last n))) k
    rw [Equiv.apply_symm_apply] at this
    change key (permInp σ (embK n w z)) (σ.symm (Fin.last n)) k = false
    rw [this]; simp [key]
  let D : Finset (BF ((n + 1) * w)) :=
    Finset.univ.image fun j : Fin w => norm (fun z => F z (pos (0 : Fin (n + 1)) j))
  have hDcard : D.card = w := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    by_contra hne
    exact out_zero_distinct hn hF hne hab
  have key := phi_restrict_abs (S := S) (O := outClasses F)
    (O' := outClasses (dropMin (fun x => F (permInp σ x)))) (psi n w σ) D
    (psi_atom n w σ) (psi_surj n w σ) ?_ ?_ ?_ ?_
  · rw [hDcard] at key
    have e := rlNo_eq n w σ S F
    unfold rlNo at *
    exact key
  · -- hO1
    intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    refine ⟨norm (fun z => F z (pos i.succ l)), Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [norm_cmp_norm, show (fun z => dropMin (fun x => F (permInp σ x)) z (pos i l)) =
      precomp (embK n w) (fun z => F (permInp σ z) (pos i.succ l)) from dropMin_pos _ i l]
    rfl
  · -- hO2
    intro o ho
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    cases i using Fin.cases with
    | zero => exact Or.inl ((triv_precomp_norm _ _).2 (by rw [hconst l]; exact Or.inl ⟨false, rfl⟩))
    | succ i =>
      refine Or.inr (Finset.mem_image.2 ⟨pos i l, Finset.mem_univ _, ?_⟩)
      rw [norm_cmp_norm, show (fun z => dropMin (fun x => F (permInp σ x)) z (pos i l)) =
        precomp (embK n w) (fun z => F (permInp σ z) (pos i.succ l)) from dropMin_pos _ i l]
      rfl
  · -- hOS
    intro o ho hT
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ho
    rcases hW p with h | h
    · exact absurd (triv_norm.2 (atom_triv h)) hT
    · exact Finset.mem_image.2 ⟨_, h, rfl⟩
  · -- hD
    intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hd
    refine ⟨Finset.mem_image.2 ⟨pos 0 j, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · exact fun h => out_zero_nontriv hn hF j (triv_norm.1 h)
    · exact (triv_precomp_norm _ _).2 (by rw [hconst j]; exact Or.inl ⟨false, rfl⟩)

/-! ### Bounds, the open lemma and the conditional step -/

/-- `Φ ≥ B` for every straight-line family containing the outputs of an `n`-key sorter. -/
def PhiBound (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ Phi S (outClasses F)

theorem phiBound_mono {n w B B' : ℕ} (h : B' ≤ B) (hB : PhiBound n w B) : PhiBound n w B' :=
  fun S F hF hS hW => h.trans (hB S F hF hS hW)

/-- **OPEN (lemma K).**  For every straight-line family containing the outputs of an
`(n+1)`-key sorter (`n ≥ 2`) there is a key (chosen by the permutation `σ`, the zeroed key being
`σ.symm (last)`) whose zero-restriction has rank loss `rlNo ≥ 4w - K`.  Only the side `c = 0`
is modelled; the experimental data (`data/keyfix/PHI.md`) concerns the maximum over keys and both
sides, with `4w - 2` attained and `K ≥ 3` needed. -/
def PhiLemmaK (K : ℕ) : Prop :=
  ∀ (n w : ℕ), 2 ≤ n → 1 ≤ w →
    ∀ (S : Finset (BF ((n + 1) * w))) (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
      IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
        ∃ σ : Equiv.Perm (Fin (n + 1)), 4 * w - K ≤ rlNo n w σ S F

/-- **OPEN (base case).**  Two keys: `Φ ≥ 4w - 2` (the data say this is tight). -/
def PhiBase2 : Prop := ∀ w : ℕ, 1 ≤ w → PhiBound 2 w (4 * w - 2)

/-- **Conditional.**  Lemma K gives the per-key step `B ↦ B + (5w - K)` for `Φ`. -/
theorem phiBound_step {K : ℕ} (hK : PhiLemmaK K) {n w B : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    (hB : PhiBound n w B) : PhiBound (n + 1) w (B + (5 * w - K)) := by
  intro S F hF hS hW
  obtain ⟨σ, hσ⟩ := hK n w hn hw S F hF hS hW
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

theorem phiBound_of_two {K : ℕ} (hK : PhiLemmaK K) {w B2 : ℕ} (hw : 1 ≤ w)
    (h : PhiBound 2 w B2) : ∀ k : ℕ, PhiBound (2 + k) w (B2 + k * (5 * w - K))
  | 0 => by simpa using h
  | k + 1 => by
    have := phiBound_step hK (n := 2 + k) (by omega) hw (phiBound_of_two hK hw h k)
    rwa [show B2 + k * (5 * w - K) + (5 * w - K) = B2 + (k + 1) * (5 * w - K) by ring] at this

/-- **Conditional theorem.**  `PhiLemmaK K` and `PhiBase2` give, for all `n ≥ 2`, `w ≥ 1`:
every straight-line family containing the outputs of an `n`-key sorter has at least
`(4w - 2) + (n - 2) * (5w - K)` non-trivial classes. -/
theorem sortFamBound_of_phi {K : ℕ} (hK : PhiLemmaK K) (hB : PhiBase2) {n w : ℕ} (hn : 2 ≤ n)
    (hw : 1 ≤ w) : SortFamBound n w ((4 * w - 2) + (n - 2) * (5 * w - K)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have h := phiBound_of_two hK hw (hB w hw) k
  intro S F hF hS hW
  rw [Nat.add_sub_cancel_left]
  exact (h S F hF hS hW).trans (phi_le_N S _)

/-- The conjectured instance `K = 2`: `N ≥ (4w - 2) + (n - 2) * (5w - 2)`. -/
theorem sortFamBound_of_phi_two (hK : PhiLemmaK 2) (hB : PhiBase2) {n w : ℕ} (hn : 2 ≤ n)
    (hw : 1 ≤ w) : SortFamBound n w ((4 * w - 2) + (n - 2) * (5 * w - 2)) :=
  sortFamBound_of_phi hK hB hn hw

end SortVsCheck
