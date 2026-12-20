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

/-- The two stable output values exhaust the two orbits under flipping
the first input and optionally the second. -/
private theorem stable_columns (op : Bool → Bool → Bool) (b : Bool)
    (h : ∀ d : Bool, ∃ a c : Bool, op a c = d ∧ op (!a) (xor b c) = d) :
    ∀ a c, op a c = op (!a) (xor b c) := by
  have test : ∀ (f : Bool → Bool → Bool) (s : Bool),
      (∀ d : Bool, ∃ a c : Bool, f a c = d ∧ f (!a) (xor s c) = d) →
      ∀ a c, f a c = f (!a) (xor s c) := by
    intro f
    have tab : f = fun a c => if a then (if c then f true true else f true false)
        else (if c then f false true else f false false) := by
      funext a c
      cases a <;> cases c <;> rfl
    rw [tab]
    generalize f true true = x
    generalize f true false = y
    generalize f false true = z
    generalize f false false = t
    cases x <;> cases y <;> cases z <;> cases t <;> decide
  exact test op b h

/-- On strict nonmaximum rows, a direct partner of any transmitting mask
must sometimes flip and sometimes stay fixed. -/
theorem lastTop_direct_partner_mixed {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w+1))
    {g v : BF (3 * (w+2))} (hg : ∀ j, Mask.Thru (pos k 0) g (maxLowResidual F k j))
    (op : Bool → Bool → Bool) (gate : maxLowResidual F k l = fun z => op (g z) (v z))
    (b : Bool) :
    ∃ z, (let x := zero (∅ : Finset (Fin 3)) z
          ∃ a, val (key x k) < val (key x a)) ∧
      v (upd (pos k 0) true z) ≠ xor b (v (upd (pos k 0) false z)) := by
  let t := pos k (0 : Fin (w+2))
  let P := fun z : Fin (3 * (w+2)) → Bool => let x := zero (∅ : Finset (Fin 3)) z
                    ∃ a, val (key x k) < val (key x a)
  by_contra hn
  have step (z) (hz : P z) : maxLowResidual F k l (upd t true z) =
      op (!(g (upd t false z))) (xor b (v (upd t false z))) := by
    have hv : v (upd t true z) = xor b (v (upd t false z)) :=
      Classical.byContradiction fun ne => hn ⟨z,hz,ne⟩
    have ne : g (upd t false z) ≠ g (upd t true z) :=
      lastTop_mask_transmits_of_nonmax hF k g hg z hz
    have eq : g (upd t true z) = !(g (upd t false z)) := by
      revert ne
      generalize g (upd t true z) = a
      generalize g (upd t false z) = c
      cases a <;> cases c <;> decide
    rw [gate]
    simp only [eq,hv]
  have stable := stable_columns op b (by
    intro d
    obtain ⟨z,hz,lt,out⟩ := allRanks_low_bit_of_nonmax hw hF k l d
    have he := zero_eq_of_all_tops_zero hz
    have pz : P z := by unfold P; rw [he]; exact lt
    refine ⟨g (upd t false z),v (upd t false z),?_,?_⟩
    · change (fun y => op (g y) (v y)) (upd t false z) = d
      rw [← gate]
      change F (zero {k} (upd (pos k 0) false z)) (pos 2 l.succ) = d
      rw [zero_upd]
      simpa [he] using out 2
    · rw [← step z pz]
      have e := congrFun (maxLowResidual_one_literal hF k l) z
      refine e.trans ?_
      obtain ⟨π,hπ⟩ := (hF z).1
      have q := congrFun (hπ (π.symm k)) l.succ
      simpa [key,out] using q.symm)
  obtain ⟨a,ha⟩ := exists_ne k
  let z : Fin (3 * (w+2)) → Bool := fun p => decide (p = pos a l.succ)
  have ht (i : Fin 3) : z (pos i 0) = false := by simp [z,pos_eq_iff,(Fin.succ_ne_zero l).symm]
  have he := zero_eq_of_all_tops_zero ht
  have hm (i : Fin 3) (hi : i ≠ a) : val (key z i) < val (key z a) := by
    rw [val_eq_zero (fun r => by simp [key,z,pos_eq_iff,hi] : ∀ r, key z i r = false)]
    exact val_pos (j := l.succ) (by simp [key,z])
  have pz : P z := by unfold P; rw [he]; exact ⟨a,hm k ha.symm⟩
  have low : maxLowResidual F k l (upd t false z) = true := by
    change F (zero {k} (upd (pos k 0) false z)) (pos 2 l.succ) = true
    rw [zero_upd]
    have q := congrFun (hF.last_of_max hm 2 (by decide)) l.succ
    simp only [Finset.erase_singleton,he]
    simpa [key,z] using q
  have high : maxLowResidual F k l (upd t true z) = false := by
    exact (congrFun (maxLowResidual_one_literal hF k l) z).trans (by simp [z,pos_eq_iff,ha.symm])
  rw [step z pz,← stable] at high
  rw [gate] at low
  exact Bool.false_ne_true (high.symm.trans low)

/-- Two wires that each transmit all maximum low bits cannot be the
two inputs of a direct gate computing even one of those bits. -/
theorem lastTop_no_two_transmitting_parents {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w+1))
    {g v : BF (3 * (w+2))} (hg : ∀ j, Mask.Thru (pos k 0) g (maxLowResidual F k j))
    (hv : ∀ j, Mask.Thru (pos k 0) v (maxLowResidual F k j))
    (op : Bool → Bool → Bool) :
    maxLowResidual F k l ≠ fun z => op (g z) (v z) := by
  intro gate
  obtain ⟨z,hz,ne⟩ := lastTop_direct_partner_mixed hw hF k l hg op gate true
  have flip := lastTop_mask_transmits_of_nonmax hF k v hv z hz
  revert ne flip
  generalize v (upd (pos k 0) false z) = a
  generalize v (upd (pos k 0) true z) = b
  cases a <;> cases b <;> decide

/-- A mask transmitting even one omitted bit realizes both values with
every prescribed pattern of the other maximum low bits. -/
theorem lastTop_mask_all_rank_pattern {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (s : Fin (w+1))
    {g : BF (3 * (w+2))} (hg : Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (d : Fin (w+1) → Bool) (b : Bool) :
    ∃ z, g z = b ∧ ∀ l, l ≠ s → ∀ r : Fin 3, F (zero {k} z) (pos r l.succ) = d l := by
  obtain ⟨a,ha⟩ := exists_ne k
  let z : Fin (3 * (w+2)) → Bool := ofKeys fun i =>
    Fin.cases false (fun l => if l = s then decide (i = a) else d l)
  have ht (i : Fin 3) : z (pos i 0) = false := by simp [z]
  have hm (i : Fin 3) (hi : i ≠ a) : val (key z i) < val (key z a) := by
    apply lt_of_le_of_ne
    · apply val_pointwise_mono
      intro j
      cases j using Fin.cases with
      | zero => simp [key,ht]
      | succ l => by_cases h : l = s <;> simp [key,z,h,hi]
    · intro he
      have q := congrFun (val_injective he) s.succ
      simp [key,z,hi] at q
  let t := pos k (0 : Fin (w+2))
  have low (l) : maxLowResidual F k l (upd t false z) =
      if l = s then true else d l := by
    change F (zero {k} (upd (pos k 0) false z)) (pos 2 l.succ) = _
    rw [zero_upd,Finset.erase_singleton,zero_eq_of_all_tops_zero ht]
    simpa [key,z] using congrFun (hF.last_of_max hm 2 (by decide)) l.succ
  have high (l) : maxLowResidual F k l (upd t true z) =
      if l = s then false else d l := by
    refine (congrFun (maxLowResidual_one_literal hF k l) z).trans ?_
    simp [z,ha.symm]
  have flip : g (upd t false z) ≠ g (upd t true z) := by
    intro e
    obtain ⟨K,hK⟩ := hg
    have eq : maxLowResidual F k s (upd t false z) = maxLowResidual F k s (upd t true z) := by
      rw [hK,hK,e]
      simp [t,upd]
    rw [low,high] at eq
    simp at eq
  have allRanks (c : Bool) (l : Fin (w+1)) (hl : l ≠ s) (r : Fin 3) :
      F (zero {k} (upd t c z)) (pos r l.succ) = d l := by
    obtain ⟨π,hπ⟩ := (hF (zero {k} (upd t c z))).1
    have ne : pos (π r) l.succ ≠ t := by simp [t,pos_eq_iff]
    simpa [key,upd_ne ne,z,hl] using congrFun (hπ r) l.succ
  by_cases hb : g (upd t false z) = b
  · exact ⟨_,hb,allRanks false⟩
  have h : g (upd t true z) = b := by
    revert hb flip
    generalize g (upd t false z) = x
    generalize g (upd t true z) = y
    cases x <;> cases y <;> cases b <;> decide
  exact ⟨_,h,allRanks true⟩

theorem lastTop_mask_pattern {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (s : Fin (w+1))
    {g : BF (3 * (w+2))} (hg : Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (d : Fin (w+1) → Bool) (b : Bool) :
    ∃ z, g z = b ∧ ∀ l, l ≠ s → maxLowResidual F k l z = d l := by
  obtain ⟨z,hz,out⟩ := lastTop_mask_all_rank_pattern hF k s hg d b
  exact ⟨z,hz,fun l hl => out l hl 2⟩

/-- A fixed wire paired with a mask cannot decode two different maximum
bits when the mask transmits a third bit. -/
theorem lastTop_no_shared_partner {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (s i j : Fin (w+1))
    (hi : i ≠ s) (hj : j ≠ s) (hij : i ≠ j)
    {g : BF (3 * (w+2))} (hg : Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (v : BF (3 * (w+2))) (op pq : Bool → Bool → Bool)
    (ei : maxLowResidual F k i = fun z => op (g z) (v z))
    (ej : maxLowResidual F k j = fun z => pq (g z) (v z)) : False := by
  have sur : Function.Surjective (fun x => (op false x, pq false x)) := by
    rintro ⟨a,b⟩
    obtain ⟨z,hz,out⟩ := lastTop_mask_pattern hF k s hg (fun l => if l = i then a else b) false
    have x := out i hi
    have y := out j hj
    simp [ei,ej,hz,hij.symm] at x y
    exact ⟨v z,Prod.ext x y⟩
  have := Fintype.card_le_of_surjective _ sur
  simp at this

private theorem third_low_bit {w : ℕ} (hw : 3 ≤ w+1) (i j : Fin (w+1)) :
    ∃ s, i ≠ s ∧ j ≠ s := by
    by_contra hn
    have sub : Finset.univ ⊆ ({i,j} : Finset (Fin (w+1))) := by
      intro s _
      by_contra h
      simp at h
      exact hn ⟨s,Ne.symm h.1,Ne.symm h.2⟩
    have h := Finset.card_le_card sub
    have c := Finset.card_insert_le i ({j} : Finset (Fin (w+1)))
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at h c
    omega

/-- With at least three low bits, all direct partners of a common
transmitting mask are pairwise distinct up to complement. -/
theorem lastTop_direct_partners_injective {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {g : BF (3 * (w+2))} (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (v : Fin (w+1) → BF (3 * (w+2))) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ l, maxLowResidual F k l = fun z => op l (g z) (v l z)) :
    Function.Injective (fun l => norm (v l)) := by
  intro i j he
  by_contra hij
  obtain ⟨s,hi,hj⟩ := third_low_bit hw i j
  obtain ⟨φ,hφ⟩ : ∃ φ : Bool → Bool, v j = fun z => φ (v i z) := by
    rcases norm_eq_cases (show norm (v j) = norm (v i) from he.symm) with e | e
    · exact ⟨id,e⟩
    · exact ⟨Bool.not,e⟩
  apply lastTop_no_shared_partner hF k s i j hi hj hij (hg s) (v i) (op i)
    (fun a b => op j a (φ b)) (gate i)
  rw [gate j,hφ]

/-- If the mask transmits a different bit, a direct output gate that
uses its mask input essentially must be XOR or XNOR. -/
theorem lastTop_direct_xor {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) {s i : Fin (w+1)} (hi : i ≠ s)
    {g v : BF (3 * (w+2))} (hg : Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (op : Bool → Bool → Bool) (gate : maxLowResidual F k i = fun z => op (g z) (v z))
    (essential : ∃ c, op false c ≠ op true c) :
    ∃ b, ∀ x y, op x y = xor b (xor x y) := by
  have row (x : Bool) : op x false ≠ op x true := by
    intro same
    have fixed (d : Bool) : op x false = d := by
      obtain ⟨z,hz,out⟩ := lastTop_mask_pattern hF k s hg (fun _ => d) x
      have e := out i hi
      rw [gate] at e
      simp only [hz] at e
      cases hv : v z <;> simp [hv,← same] at e <;> exact e
    exact Bool.false_ne_true ((fixed false).symm.trans (fixed true))
  refine ⟨op false false,?_⟩
  revert essential row
  have tab : op = fun a c => if a then (if c then op true true else op true false)
      else (if c then op false true else op false false) := by
    funext a c
    cases a <;> cases c <;> rfl
  rw [tab]
  generalize op true true = x
  generalize op true false = y
  generalize op false true = z
  generalize op false false = t
  cases x <;> cases y <;> cases z <;> cases t <;> decide

/-- An essential direct partner cannot be any rank’s low output up to
complement. A third bit lets the mask vary with both outputs fixed. -/
theorem lastTop_partner_not_rank {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k r : Fin 3) (i j : Fin (w+1))
    {g v : BF (3 * (w+2))} (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (op : Bool → Bool → Bool) (gate : maxLowResidual F k i = fun z => op (g z) (v z))
    (essential : ∃ c, op false c ≠ op true c) :
    norm v ≠ norm (fun z => F (zero {k} z) (pos r j.succ)) := by
  intro he
  obtain ⟨s,hi,hj⟩ := third_low_bit hw i j
  obtain ⟨b,hb⟩ := lastTop_direct_xor hF k hi (hg s) op gate essential
  obtain ⟨φ,hφ⟩ : ∃ φ : Bool → Bool, v = fun z => φ (F (zero {k} z) (pos r j.succ)) := by
    rcases norm_eq_cases he with e | e
    · exact ⟨id,e⟩
    · exact ⟨Bool.not,e⟩
  have fixed (x : Bool) : xor b (xor x (φ false)) = false := by
    obtain ⟨z,hz,out⟩ := lastTop_mask_all_rank_pattern hF k s (hg s) (fun _ => false) x
    have eq : maxLowResidual F k i z = false := out i hi 2
    rw [gate] at eq
    simpa only [hz,hφ,out j hj r,hb] using eq
  have e := (fixed false).trans (fixed true).symm
  cases b <;> cases h : φ false <;> simp [h] at e

/-- At exact loss one, a parent made constant cannot produce a surviving
gate class distinct from the other parent, even if that parent depends on t. -/
theorem tight_constant_parent {m : ℕ} {t : Fin m} {T : Finset (BF m)}
    {g v f : BF m} (hg : g ∈ T) (hgT : ¬Triv g)
    (hc : ∃ b, precomp (upd t false) g = fun _ => b)
    (htight : N (T.image (precomp (upd t false))) + 1 = N T)
    (hf : f ∈ T) (nt : ¬Triv (precomp (upd t false) f)) (hv : IsWire T v)
    (op : Bool → Bool → Bool) (gate : f = fun z => op (g z) (v z)) :
    norm v = norm f := by
  let e := upd t false
  let K : Finset (BF m) := {norm g}
  obtain ⟨b,hb⟩ := hc
  have dead (u : BF m) (hu : norm u ∈ K) : Triv (precomp e u) :=
    (triv_congr (cmp_congr e (Finset.mem_singleton.mp hu))).mpr (.inl ⟨b,hb⟩)
  have eq : precomp e f = fun z => op b (precomp e v z) := by
    funext z
    rw [gate]
    exact congrArg (fun a => op a (v (e z))) (congrFun hb z)
  have same : norm (precomp e v) = norm (precomp e f) := by
    rw [eq]
    rcases comp_bool (op b) (precomp e v) with ⟨c,h⟩ | h
    · exact (nt (.inl ⟨c,eq.trans h⟩)).elim
    exact h.symm
  have nv : ¬Triv (precomp e v) := fun h => nt ((triv_congr same).mp h)
  have vt : ¬Triv v := fun h => nv (triv_cmp e (upd_atom t false) h)
  have rigid := drop_set_tight e (upd_atom t false) K (S := T)
    (fun _ hk => ⟨g,hg,hgT,(Finset.mem_singleton.mp hk).symm⟩)
    (fun u _ hu => Or.inl (dead u hu)) (by simpa [K,e] using htight)
    hf (fun h => nt (triv_cmp e (upd_atom t false) h)) (fun h => nt (dead f h))
  exact rigid.2 v (hv.resolve_left (fun h => vt (atom_triv h))) vt (fun h => nv (dead v h)) same

/-- A transmitting mask with constant zero cofactor cannot be an essential
input of a direct maximum low gate in the tight residual. -/
theorem lastTop_tight_no_constant_direct {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (i : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {g v : BF (3 * (w+2))}
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (hmem : g ∈ T) (hgT : ¬Triv g)
    (hc : ∃ b, precomp (upd (pos k 0) false) g = fun _ => b)
    (htight : N (T.image (precomp (upd (pos k 0) false))) + 1 = N T)
    (hf : maxLowResidual F k i ∈ T) (hv : IsWire T v)
    (op : Bool → Bool → Bool) (essential : ∃ c, op false c ≠ op true c) :
    maxLowResidual F k i ≠ fun z => op (g z) (v z) := by
  intro gate
  exact lastTop_partner_not_rank hw hF k 2 i i hg op gate essential
    (tight_constant_parent hmem hgT hc htight hf ((maxLowResidual_zero_classes hF k).1 i) hv op gate)

/-- The XOR form preserves distinct partner classes on the zero slice
without requiring a tight count or any hypothesis on the mask cofactor. -/
theorem lastTop_zero_partners_injective {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {g : BF (3 * (w+2))} (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (v : Fin (w+1) → BF (3 * (w+2))) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ l, maxLowResidual F k l = fun z => op l (g z) (v l z))
    (essential : ∀ l, ∃ c, op l false c ≠ op l true c) :
    Function.Injective (fun l => norm (precomp (upd (pos k 0) false) (v l))) := by
  let e := upd (pos k (0 : Fin (w+2))) false
  have form (i : Fin (w+1)) : ∃ b, ∀ x y, op i x y = xor b (xor x y) := by
    have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
    obtain ⟨s,hs⟩ := exists_ne i
    exact lastTop_direct_xor hF k hs.symm (hg s) (op i) (gate i) (essential i)
  intro i j he
  obtain ⟨a,ha⟩ := form i
  obtain ⟨b,hb⟩ := form j
  obtain ⟨c,hc⟩ : ∃ c, ∀ z, v i (e z) = xor c (v j (e z)) := by
    rcases norm_eq_cases he with h | h
    · exact ⟨false,fun z => by simpa [precomp,e] using congrFun h z⟩
    · exact ⟨true,fun z => by simpa [precomp,e] using congrFun h z⟩
  let f := fun l => precomp e (maxLowResidual F k l)
  have eq : f i = fun z => xor (xor a (xor b c)) (f j z) := by
    funext z
    simp only [f,precomp,gate,ha,hb,hc]
    cases a <;> cases b <;> cases c <;> cases g (e z) <;> cases v j (e z) <;> rfl
  apply (maxLowResidual_zero_classes hF k).2
  change norm (f i) = norm (f j)
  rcases comp_bool (fun x => xor (xor a (xor b c)) x) (f j) with ⟨d,hd⟩ | h
  · exact ((maxLowResidual_zero_classes hF k).1 i (.inl ⟨d,eq.trans hd⟩)).elim
  rw [eq]
  exact h

/-- In the singleton rigidity conclusion of Mask.Masked.tight_singleton,
an essential direct partner survives outside every low rank output class. -/
theorem lastTop_zero_partner_internal {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (i : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {g v : BF (3 * (w+2))}
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (hv : IsWire T v) (op : Bool → Bool → Bool)
    (gate : maxLowResidual F k i = fun z => op (g z) (v z))
    (essential : ∃ c, op false c ≠ op true c)
    (ranks : ∀ (r : Fin 3) (j : Fin (w+1)), IsWire T (fun z => F (zero {k} z) (pos r j.succ)))
    (rigid : let e := upd (pos k 0) false
             ∀ u ∈ T, ¬Triv u → norm u ≠ norm g →
               ¬Triv (precomp e u) ∧ ∀ f ∈ T, ¬Triv f → norm f ≠ norm g →
                 norm (precomp e f) = norm (precomp e u) → norm f = norm u) :
    let e := upd (pos k 0) false
    v ∈ T ∧ ¬Triv (precomp e v) ∧ ∀ (r : Fin 3) (j : Fin (w+1)),
      norm (precomp e v) ≠ norm (precomp e (fun z => F (zero {k} z) (pos r j.succ))) := by
  let t := pos k (0 : Fin (w+2))
  let e := upd t false
  have mixed := lastTop_direct_partner_mixed (by omega) hF k i hg op gate
  obtain ⟨z,hz,stay⟩ := mixed true
  have eq : v (upd t true z) = v (upd t false z) := by
    change v (upd t true z) ≠ xor true (v (upd t false z)) at stay
    revert stay
    generalize v (upd t true z) = a
    generalize v (upd t false z) = b
    cases a <;> cases b <;> decide
  have nt : ¬Triv v := by
    intro h
    rcases h with ⟨b,hb⟩ | ⟨p,b,hb⟩
    · obtain ⟨y,_,ne⟩ := mixed false
      simp [hb] at ne
    by_cases hp : p = t
    · subst p
      rw [hb] at eq
      cases b <;> simp at eq
    obtain ⟨y,_,ne⟩ := mixed false
    change v (upd t true y) ≠ xor false (v (upd t false y)) at ne
    simp [hb,upd_ne hp] at ne
  have vg : norm v ≠ norm g := by
    intro h
    have flip := lastTop_mask_transmits_of_nonmax hF k g hg z hz
    apply flip
    rcases norm_eq_cases h with he | he
    · rw [he] at eq
      exact eq.symm
    · rw [he] at eq
      simpa [t] using congrArg Bool.not eq.symm
  have mem := hv.resolve_left (fun a => nt (atom_triv a))
  obtain ⟨surv,inj⟩ := rigid v mem nt vg
  refine ⟨mem,surv,?_⟩
  intro r j same
  let f := fun z => F (zero {k} z) (pos r j.succ)
  have ft : ¬Triv f := fun h => surv ((triv_congr same).mpr (triv_cmp e (upd_atom t false) h))
  have fg : norm f ≠ norm g := by
    intro h
    obtain ⟨s,hs,_⟩ := third_low_bit hw j j
    obtain ⟨x,hx,ox⟩ := lastTop_mask_all_rank_pattern hF k s (hg s) (fun _ => false) true
    obtain ⟨y,hy,oy⟩ := lastTop_mask_all_rank_pattern hF k s (hg s) (fun _ => false) false
    have x0 : f x = false := ox j hs r
    have y0 : f y = false := oy j hs r
    rcases norm_eq_cases h with he | he
    · simp [he,hx] at x0
    · simp [he,hy] at y0
  exact lastTop_partner_not_rank hw hF k r i j hg op gate essential
    (inj f ((ranks r j).resolve_left (fun a => ft (atom_triv a))) ft fg same.symm).symm

/-- Under direct essential decoding, the zero slice contains at least
one internal nontrivial class per low bit, counted up to complement. -/
theorem lastTop_internal_count {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (ranks : ∀ (r : Fin 3) (j : Fin (w+1)), IsWire T (fun z => F (zero {k} z) (pos r j.succ)))
    (rigid : let e := upd (pos k 0) false
             ∀ u ∈ T, ¬Triv u → norm u ≠ norm g →
               ¬Triv (precomp e u) ∧ ∀ f ∈ T, ¬Triv f → norm f ≠ norm g →
                 norm (precomp e f) = norm (precomp e u) → norm f = norm u) :
    let e := upd (pos k 0) false
    w+1 ≤ (((T.image (precomp e)).image norm).filter (fun f => ¬Triv f ∧
      ∀ (r : Fin 3) (j : Fin (w+1)), f ≠ norm (precomp e (fun z =>
        F (zero {k} z) (pos r j.succ))))).card := by
  intro e
  let u := fun i => norm (precomp e (v i))
  have inj : Function.Injective u :=
    lastTop_zero_partners_injective (by omega) hF k hg v op gate essential
  have card : (Finset.univ.image u).card = w+1 := by rw [Finset.card_image_of_injective _ inj]; simp
  refine card.ge.trans ?_
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨mem,nt,out⟩ := lastTop_zero_partner_internal hw hF k i hg (hv i) (op i)
    (gate i) (essential i) ranks rigid
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem norm
    (Finset.mem_image_of_mem (precomp e) mem),fun ht => nt (triv_norm.mp ht),out⟩

/-- The masking reader costs a class in addition to all maximum low
outputs on the opposite slice, regardless of their decoding paths. -/
theorem lastTop_masked_one_loss {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hm : Mask.Masked (pos k 0) false T)
    (hW : ∀ l, IsWire T (maxLowResidual F k l)) :
    N (T.image (precomp (upd (pos k 0) true))) + (w+1) + 1 ≤ N T := by
  let t := pos k (0 : Fin (w+2))
  let e := upd t true
  let f := maxLowResidual F k
  obtain ⟨g,hg,op,h,wh,ih,ge,ng,dg,th,_⟩ := hm
  have nt (l) : ¬Triv (f l) :=
    fun a => (maxLowResidual_zero_classes hF k).1 l (triv_cmp _ (upd_atom t false) a)
  have mem (l) : f l ∈ T := (hW l).resolve_left (fun a => nt l (atom_triv a))
  let K := Finset.univ.image (fun l => norm (f l))
  have inj : Function.Injective (fun l => norm (f l)) :=
    fun _ _ a => (maxLowResidual_zero_classes hF k).2 (cmp_congr (upd t false) a)
  have outside : norm g ∉ K := by
    intro a
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp a
    have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
    obtain ⟨s,hs⟩ := exists_ne l
    obtain ⟨x,hx,ox⟩ := lastTop_mask_pattern hF k s (th _ (mem s) (nt s)) (fun _ => false) true
    obtain ⟨y,hy,oy⟩ := lastTop_mask_pattern hF k s (th _ (mem s) (nt s)) (fun _ => false) false
    have x0 : f l x = false := ox l hs.symm
    have y0 : f l y = false := oy l hs.symm
    rcases norm_eq_cases eq with he | he
    · simp [he,hx] at x0
    · simp [he,hy] at y0
  have card : (insert (norm g) K).card = w+1+1 := by
    rw [Finset.card_insert_of_notMem outside]
    simp [K,Finset.card_image_of_injective _ inj]
  change N (T.image (precomp e)) + (w+1) + 1 ≤ N T
  suffices N (T.image (precomp e)) + (insert (norm g) K).card ≤ N T by omega
  apply drop_set e (upd_atom t true)
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | a
    · exact ⟨g,hg,ng,rfl⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp a
    exact ⟨f l,mem l,nt l,rfl⟩
  intro u _ hu
  rcases Finset.mem_insert.mp hu with eq | a
  · have ue := cmp_congr e eq
    rcases Mask.kill_g true wh ih ge with tr | ⟨v,hv,nv,iv,ve⟩
    · exact Or.inl ((triv_congr ue).mpr tr)
    refine Or.inr ⟨v,hv,nv,?_,ve.trans ue.symm⟩
    intro bad
    rcases Finset.mem_insert.mp bad with vg | vk
    · exact dg (Mask.indepOf_congr vg iv)
    obtain ⟨l,_,vf⟩ := Finset.mem_image.mp vk
    exact maxLow_depends hF k l (Mask.indepOf_congr vf.symm iv)
  obtain ⟨l,_,eq⟩ := Finset.mem_image.mp a
  refine Or.inl ((triv_congr (cmp_congr e eq)).mp ?_)
  rw [show precomp e (f l) = _ from maxLowResidual_one_literal hF k l]
  exact atom_triv (.inr ⟨pos k l.succ,rfl⟩)

/-- The opposite slice of the tight residual has at most B minus the
low width many classes. No direct gate assumption is needed. -/
theorem muxResidual_tight_one_bound {w B : ℕ} (hw : 2 ≤ w+1) (hB : SortFamBound 3 (w+1) B)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : N (twoTopZeroW S i j) = B + 1) :
    N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) true))) + (w+1) ≤ B := by
  have hm := (muxResidual_tight hB hF hS hW hij hik hjk hN).2.2.2
  have wires (l) : IsWire (twoTopZeroW S i j) (maxLowResidual F k l) := by
    have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
      have hR := univ_erase_pair i j k hjk hij hik
      have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
      rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
      rfl
    rw [ht]
    exact isWire_cmp _ (zero_atom {k}) (hW (pos 2 l.succ))
  exact Nat.le_of_succ_le_succ ((lastTop_masked_one_loss hw hF k hm wires).trans hN.le)

end SortVsCheck
