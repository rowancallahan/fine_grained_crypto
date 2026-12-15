module

public import SortVsCheck.AstraMaskLiteral

/-! # Excluding low rank outputs as final-top AND partners -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

private theorem val_pointwise_mono : ∀ {w : ℕ} {u v : Fin w → Bool},
    (∀ i, (u i).toNat ≤ (v i).toNat) → val u ≤ val v
  | 0, _, _, _ => by rfl
  | w + 1, u, v, h => by
    have hi := val_pointwise_mono (u := fun i : Fin w => u i.castSucc)
      (v := fun i : Fin w => v i.castSucc) (fun i => h i.castSucc)
    have hl := h (Fin.last w)
    simp only [val]
    omega

private theorem zero_eq_of_all_tops_zero {w : ℕ} {z : Fin (3 * (w + 2)) → Bool}
    (hz : ∀ i : Fin 3, z (pos i 0) = false) :
    zero (∅ : Finset (Fin 3)) z = z := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  by_cases h : j = 0
  · subst j
    simp [hz]
  · simp [h]

/-- Each prescribed low-output coordinate admits strict-nonmaximum zero-top
rows on which that coordinate is either Boolean value at every rank. -/
theorem allRanks_low_bit_of_nonmax {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w + 1)) (d : Bool) :
    ∃ z : Fin (3 * (w + 2)) → Bool,
      (∀ i : Fin 3, z (pos i 0) = false) ∧
      (∃ a, val (key z k) < val (key z a)) ∧
      ∀ r : Fin 3, F z (pos r l.succ) = d := by
  let l₀ : Fin (w + 1) := 0
  let l₁ : Fin (w + 1) := ⟨1, by omega⟩
  have hd : l₀ ≠ l₁ := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  obtain ⟨s, hsl⟩ : ∃ s : Fin (w + 1), s ≠ l := by
    by_cases h : l₀ = l
    · exact ⟨l₁, fun e => hd (h.trans e.symm)⟩
    · exact ⟨l₀, h⟩
  have hother : ∀ k : Fin 3, ∃ a : Fin 3, a ≠ k := by decide
  obtain ⟨a, hak⟩ := hother k
  let z : Fin (3 * (w + 2)) → Bool := ofKeys fun i j =>
    if j = l.succ then d else decide (i = a ∧ j = s.succ)
  have hz (i : Fin 3) : z (pos i 0) = false := by
    simp [z, (Fin.succ_ne_zero l).symm, (Fin.succ_ne_zero s).symm]
  have hs : s.succ ≠ l.succ := fun e => hsl (Fin.succ_inj.mp e)
  have hks : key z k s.succ = false := by simp [key, z, hs, hak.symm]
  have has : key z a s.succ = true := by simp [key, z, hs]
  have hlt : val (key z k) < val (key z a) := by
    apply lt_of_le_of_ne
    · apply val_pointwise_mono
      intro j
      by_cases hj : j = l.succ
      · simp [key, z, hj]
      · simp [key, z, hj, hak.symm]
    · intro h
      have he := congrFun (val_injective h) s.succ
      rw [hks, has] at he
      contradiction
  refine ⟨z, hz, ⟨a, hlt⟩, fun r => ?_⟩
  obtain ⟨π, hπ⟩ := (hF z).1
  have he := congrFun (hπ r) l.succ
  simpa [key, z] using he

/-- The AND partner's class is distinct from every rank's low-output class
on the all-zero-top slice. This needs only the mask factorization hypotheses. -/
theorem lastTop_and_partner_not_rank_class {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (h : BF (3 * (w + 2)))
    (hI : IndepOf (pos k 0) h) (α β γ : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0)
      (fun z => xor γ (xor α (z (pos k 0)) && xor β (h z))) (maxLowResidual F k l))
    (r : Fin 3) (l : Fin (w + 1)) :
    norm (precomp (zero ∅) (fun z => xor β (h z))) ≠
      norm (precomp (zero ∅) (fun z => F z (pos r l.succ))) := by
  have htest (d : Bool) : ∃ z,
      precomp (zero ∅) (fun z => xor β (h z)) z = true ∧
      precomp (zero ∅) (fun z => F z (pos r l.succ)) z = d := by
    obtain ⟨z, hz, hlt, hout⟩ := allRanks_low_bit_of_nonmax hw hF k l d
    have hzero := zero_eq_of_all_tops_zero hz
    have he := lastTop_and_partner_enabled hF k h hI α β γ hg z
      (by rw [hzero]; exact hlt)
    exact ⟨z, by simpa [precomp, hzero] using he, by simpa [precomp, hzero] using hout r⟩
  intro he
  rcases norm_eq_cases he with he | he
  · obtain ⟨z, h1, h2⟩ := htest false
    have hz := congrFun he z
    rw [h1, h2] at hz
    contradiction
  · obtain ⟨z, h1, h2⟩ := htest true
    have hz := congrFun he z
    change precomp (zero ∅) (fun z => xor β (h z)) z =
      !(precomp (zero ∅) (fun z => F z (pos r l.succ)) z) at hz
    rw [h1, h2] at hz
    contradiction

private theorem maxLow_depends {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w + 1)) :
    ¬IndepOf (pos k 0) (maxLowResidual F k l) := by
  intro hI
  have hother : ∀ k : Fin 3, ∃ a : Fin 3, a ≠ k := by decide
  obtain ⟨a, hak⟩ := hother k
  let z : Fin (3 * (w + 2)) → Bool := fun p => decide (p = pos a l.succ)
  have htop (i : Fin 3) : z (pos i 0) = false := by
    simp [z, pos_eq_iff, (Fin.succ_ne_zero l).symm]
  have hzero : zero ({k} : Finset (Fin 3)) z = z := by
    funext p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    by_cases hj : j = 0
    · subst j
      simp [htop]
    · simp [hj]
  have hpos : 0 < val (key z a) := val_pos (j := l.succ) (by simp [key, z])
  have hlt (i : Fin 3) (hi : i ≠ a) : val (key z i) < val (key z a) := by
    have hz : val (key z i) = 0 := val_eq_zero (fun r => by simp [key, z, pos_eq_iff, hi])
    omega
  have hout := congrFun (hF.last_of_max hlt 2 (by decide)) l.succ
  have hv : maxLowResidual F k l z = true := by
    change F (zero {k} z) (pos 2 l.succ) = true
    rw [hzero]
    simpa [key, z] using hout
  have h1 := congrFun (maxLowResidual_one_literal hF k l) z
  change maxLowResidual F k l (upd (pos k 0) true z) = z (pos k l.succ) at h1
  rw [hI z true, hv] at h1
  simp [z, pos_eq_iff, hak.symm] at h1

/-- In an exact one-loss AND-masked family containing the maximum low output,
no class independent of the last top can coincide with that output's zero-slice
class. The masking reader itself is excluded by its constant cofactor. -/
theorem tight_and_mask_no_independent_max_overlap {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) {k : Fin 3}
    {T : Finset (BF (3 * (w + 2)))} (hm : MaskedOp AndType (pos k 0) false T)
    (htight : N (T.image (precomp (upd (pos k 0) false))) + 1 = N T)
    (l : Fin (w + 1)) (hf : maxLowResidual F k l ∈ T)
    {u : BF (3 * (w + 2))} (hu : u ∈ T) (huI : IndepOf (pos k 0) u) :
    norm (precomp (upd (pos k 0) false) u) ≠
      norm (precomp (upd (pos k 0) false) (maxLowResidual F k l)) := by
  let t := pos (w := w + 2) k 0
  let f := maxLowResidual F k l
  have hzero : ¬Triv (precomp (upd t false) f) := (maxLowResidual_zero_classes hF k).1 l
  have hfT : ¬Triv f := fun h => hzero (triv_cmp _ (upd_atom t false) h)
  obtain ⟨g, hg, op, p, hop, hp, hpI, hge, hgT, hgI, _, _⟩ := hm
  obtain ⟨α, β, γ, hAnd⟩ := hop
  have hgConst : precomp (upd t α) g = fun _ => γ := by
    funext z
    rw [hge]
    change op ((upd t α z) t) (p (upd t α z)) = γ
    rw [upd_same, hAnd]
    cases α <;> cases γ <;> cases p (upd t _ z) <;> rfl
  have hfK : norm f ≠ norm g := by
    intro hfg
    rcases norm_eq_cases (cmp_congr (upd t α) hfg) with he | he
    · rw [hgConst] at he
      cases α
      · exact hzero (.inl ⟨γ, he⟩)
      · rw [maxLowResidual_one_literal hF k l] at he
        have ha := congrFun he (fun _ => false)
        have hb := congrFun he (fun _ => true)
        exact Bool.false_ne_true (ha.trans hb.symm)
    · rw [hgConst] at he
      cases α
      · exact hzero (.inl ⟨!γ, he⟩)
      · rw [maxLowResidual_one_literal hF k l] at he
        have ha := congrFun he (fun _ => false)
        have hb := congrFun he (fun _ => true)
        exact Bool.false_ne_true (ha.trans hb.symm)
  have hK : ∀ q ∈ ({norm g} : Finset (BF (3 * (w + 2)))), ∃ v ∈ T, ¬Triv v ∧ norm v = q := by
    intro q hq
    exact ⟨g, hg, hgT, (Finset.mem_singleton.mp hq).symm⟩
  have hdead : ∀ v ∈ T, norm v ∈ ({norm g} : Finset (BF (3 * (w + 2)))) →
      Triv (precomp (upd t false) v) ∨ ∃ q ∈ T, ¬Triv q ∧ norm q ∉ ({norm g} : Finset (BF (3 * (w + 2)))) ∧
        norm (precomp (upd t false) q) = norm (precomp (upd t false) v) := by
    intro v _ hv
    have he := cmp_congr (upd t false) (Finset.mem_singleton.mp hv)
    rcases Mask.kill_g false hp hpI hge with ht | ⟨q, hq, hqT, hqI, hqe⟩
    · exact Or.inl ((triv_congr he).2 ht)
    · exact Or.inr ⟨q, hq, hqT,
        fun hqK => hgI (Mask.indepOf_congr (Finset.mem_singleton.mp hqK) hqI), hqe.trans he.symm⟩
  intro he
  have huT : ¬Triv u := fun ht =>
    hzero ((triv_congr he).1 (triv_cmp _ (upd_atom t false) ht))
  have huK : norm u ∉ ({norm g} : Finset (BF (3 * (w + 2)))) :=
    fun h => hgI (Mask.indepOf_congr (Finset.mem_singleton.mp h) huI)
  have hkeep := drop_set_tight (upd t false) (upd_atom t false) {norm g} hK hdead
    (by simpa using htight) hf hfT (by simpa using hfK)
  exact maxLow_depends hF k l (Mask.indepOf_congr (hkeep.2 u hu huT huK he) huI)

/-- Specialize the independent-class exclusion to the original double-zero family. -/
theorem twoTopZeroW_tight_and_no_independent_max_overlap {w : ℕ}
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hW : ∀ q, IsWire S (fun z => F z q))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hm : MaskedOp AndType (pos k 0) false (twoTopZeroW S i j))
    (htight : N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) false))) + 1 =
      N (twoTopZeroW S i j))
    (l : Fin (w + 1)) {u : BF (3 * (w + 2))}
    (hu : u ∈ twoTopZeroW S i j) (huI : IndepOf (pos k 0) u) :
    norm (precomp (upd (pos k 0) false) u) ≠
      norm (precomp (upd (pos k 0) false) (maxLowResidual F k l)) := by
  apply tight_and_mask_no_independent_max_overlap hF hm htight l _ hu huI
  have hT : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j, k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [hT]
  exact (isWire_cmp _ (zero_atom {k}) (hW (pos 2 l.succ))).resolve_left
    (fun h => (maxLowResidual_zero_classes hF k).1 l
      (triv_cmp _ (upd_atom (pos k 0) false) (atom_triv h)))

end SortVsCheck
