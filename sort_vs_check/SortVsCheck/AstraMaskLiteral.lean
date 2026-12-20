module

public import SortVsCheck.AstraTight
public import SortVsCheck.IsoMaskXorH1
public import SortVsCheck.Monotone

/-! # A last-top mask must transmit on strict nonmaximum rows -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- If the singled key is strictly below another key when all tops are zero,
raising its top changes at least one maximum low output. -/
theorem maxLowResidual_changes_of_nonmax {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (z : Fin (3 * (w + 2)) → Bool)
    (h : let x := zero (∅ : Finset (Fin 3)) z
      ∃ a, val (key x k) < val (key x a)) :
    ∃ l : Fin (w + 1), maxLowResidual F k l (upd (pos k 0) false z) ≠
      maxLowResidual F k l (upd (pos k 0) true z) := by
  let x := zero (∅ : Finset (Fin 3)) z
  obtain ⟨a, ha⟩ := h
  change val (key x k) < val (key x a) at ha
  have h0 : zero ({k} : Finset (Fin 3)) (upd (pos k 0) false z) = x := by
    rw [zero_upd]
    simp [x]
  obtain ⟨π, hπ⟩ := (hF x).1
  have hle : val (key x a) ≤ val (key (F x) 2) := by
    have e := (hF x).2 (π.symm a) 2 (Fin.le_def.mpr (by have := (π.symm a).isLt; omega))
    rwa [hπ, π.apply_symm_apply] at e
  by_contra hno
  push Not at hno
  have hkey : key (F x) 2 = key x k := by
    funext l
    cases l using Fin.cases with
    | zero =>
      have ht := congrFun (hπ 2) 0
      simpa [key, x] using ht
    | succ l =>
      have e := hno l
      rw [show maxLowResidual F k l (upd (pos k 0) true z) = z (pos k l.succ) from
        congrFun (maxLowResidual_one_literal hF k l) z] at e
      change F (zero {k} (upd (pos k 0) false z)) (pos 2 l.succ) = _ at e
      rw [h0] at e
      simpa [key, x] using e
  rw [hkey] at hle
  omega

/-- Every mask through which the maximum outputs depend on the final top
must transmit that top on a strict nonmaximum row. -/
theorem lastTop_mask_transmits_of_nonmax {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    (g : BF (3 * (w + 2))) (hg : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    (z : Fin (3 * (w + 2)) → Bool)
    (h : let x := zero (∅ : Finset (Fin 3)) z
      ∃ a, val (key x k) < val (key x a)) :
    g (upd (pos k 0) false z) ≠ g (upd (pos k 0) true z) := by
  obtain ⟨l, hl⟩ := maxLowResidual_changes_of_nonmax hF k z h
  obtain ⟨K, hK⟩ := hg l
  intro he
  apply hl
  rw [hK, hK, he]
  congr 1
  funext p
  by_cases hp : p = pos k 0
  · simp [hp]
  · simp [upd_ne hp]

/-- For either setting of any input coordinate, some assignment with that
setting makes the singled key strictly nonmaximum once the top bits are zeroed. -/
theorem lastTop_nonmax_at_coordinate {w : ℕ} (hw : 2 ≤ w + 1)
    (k : Fin 3) (p : Fin (3 * (w + 2))) (d : Bool) :
    ∃ z : Fin (3 * (w + 2)) → Bool, z p = d ∧
      let x := zero (∅ : Finset (Fin 3)) z
      ∃ a, val (key x k) < val (key x a) := by
  obtain ⟨q, r, rfl⟩ := pos_surjective p
  have hchoice : ∀ k q : Fin 3, ∃ a : Fin 3, a ≠ k ∧ a ≠ q := by decide
  obtain ⟨a, hak, haq⟩ := hchoice k q
  let l₀ : Fin (w + 1) := 0
  let l₁ : Fin (w + 1) := ⟨1, by omega⟩
  have hdiff : l₀.succ ≠ l₁.succ := by
    intro h
    have hv := congrArg Fin.val h
    change 1 = 2 at hv
    omega
  obtain ⟨l, hl⟩ : ∃ l : Fin (w + 1), l.succ ≠ r := by
    by_cases h : l₀.succ = r
    · exact ⟨l₁, fun e => hdiff (h.trans e.symm)⟩
    · exact ⟨l₀, h⟩
  let z : Fin (3 * (w + 2)) → Bool :=
    ofKeys fun b s => if b = q ∧ s = r then d else decide (b = a)
  refine ⟨z, by simp [z], a, ?_⟩
  let x := zero (∅ : Finset (Fin 3)) z
  change val (key x k) < val (key x a)
  have htop (b : Fin 3) : key x b 0 = false := by simp [key, x]
  have hones : (fun l : Fin (w + 1) => key x a l.succ) = fun _ => true := by
    funext l
    simp [key, x, z, haq]
  have hmiss : key x k l.succ = false := by simp [key, x, z, hl, hak.symm]
  rw [val_cons (key x k), val_cons (key x a), htop k, htop a, hones]
  simp only [Bool.toNat_false, zero_mul, zero_add]
  let low := fun l : Fin (w + 1) => key x k l.succ
  have hlt := val_lt low
  have hfull := val_const_true (w + 1)
  have hne : val low ≠ val (fun _ : Fin (w + 1) => true) := by
    intro he
    have hv := congrFun (val_injective he) l
    exact Bool.false_ne_true (hmiss.symm.trans hv)
  change val low < val (fun _ : Fin (w + 1) => true)
  omega

/-- Every choice of input coordinate and value occurs on a row where setting
the last top from zero to one changes a maximum low output. -/
theorem maxLowResidual_changes_at_coordinate {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    (p : Fin (3 * (w + 2))) (d : Bool) :
    ∃ z : Fin (3 * (w + 2)) → Bool, z p = d ∧ ∃ l : Fin (w + 1),
      maxLowResidual F k l (upd (pos k 0) false z) ≠
        maxLowResidual F k l (upd (pos k 0) true z) := by
  obtain ⟨z, hz, hnon⟩ := lastTop_nonmax_at_coordinate hw k p d
  exact ⟨z, hz, maxLowResidual_changes_of_nonmax hF k z hnon⟩

/-- Both values of a proposed literal partner admit a row where the top
must pass through the mask. Thus neither column of the binary operator can
be constant. This excludes all AND-type masks with a literal partner. -/
theorem lastTop_literal_mask_columns {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    {p : Fin (3 * (w + 2))} (hp : p ≠ pos k 0)
    (op : Bool → Bool → Bool) (b : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0) (fun z => op (z (pos k 0)) (xor b (z p)))
      (maxLowResidual F k l)) :
    ∀ d, op false d ≠ op true d := by
  intro d
  obtain ⟨z, hz, hnon⟩ := lastTop_nonmax_at_coordinate hw k p (xor b d)
  have h := lastTop_mask_transmits_of_nonmax hF k _ hg z hnon
  have hxor : xor b (xor b d) = d := by cases b <;> cases d <;> rfl
  simpa [upd_ne hp, hz, hxor] using h

/-- In an AND-type mask, the signed partner is true on every row on which
the singled key is strictly below another key before raising its top. -/
theorem lastTop_and_partner_enabled {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (h : BF (3 * (w + 2)))
    (hI : IndepOf (pos k 0) h) (α β γ : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0)
      (fun z => xor γ (xor α (z (pos k 0)) && xor β (h z))) (maxLowResidual F k l))
    (z : Fin (3 * (w + 2)) → Bool)
    (hz : let x := zero (∅ : Finset (Fin 3)) z
      ∃ a, val (key x k) < val (key x a)) :
    xor β (h z) = true := by
  have ht := lastTop_mask_transmits_of_nonmax hF k _ hg z hz
  cases hb : xor β (h z)
  · exfalso
    apply ht
    simp [hI z false, hI z true, hb]
  · rfl

/-- For an AND-type mask through which all nontrivial double-zero residual
wires factor, the partner cannot be a signed literal of any other coordinate. -/
theorem twoTopZeroW_and_mask_no_literal {w : ℕ} (hw : 2 ≤ w + 1)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p : Fin (3 * (w + 2))} (hp : p ≠ pos k 0) {op : Bool → Bool → Bool}
    (hAnd : AndType op) (b : Bool)
    (hg : ∀ f ∈ twoTopZeroW S i j, ¬Triv f →
      Mask.Thru (pos k 0) (fun z => op (z (pos k 0)) (xor b (z p))) f) : False := by
  have hT : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j, k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  have hl (l : Fin (w + 1)) : ¬Triv (maxLowResidual F k l) :=
    fun h => (maxLowResidual_zero_classes hF k).1 l (triv_cmp _ (upd_atom (pos k 0) false) h)
  have hh (l : Fin (w + 1)) :
      Mask.Thru (pos k 0) (fun z => op (z (pos k 0)) (xor b (z p))) (maxLowResidual F k l) := by
    apply hg _ _ (hl l)
    rw [hT]
    exact (isWire_cmp _ (zero_atom {k}) (hW (pos 2 l.succ))).resolve_left
      (fun h => hl l (atom_triv h))
  have h := lastTop_literal_mask_columns hw hF k hp op b hh
  obtain ⟨α, β, γ, hAnd⟩ := hAnd
  exact h β (by rw [hAnd false β, hAnd true β]; cases α <;> cases β <;> rfl)


/-- Every literal mask transmitting all maximum low bits needs more than
one binary gate with an independent partner to recover any such bit. -/
theorem lastTop_literal_no_direct_max {w : ℕ} (hw : 2 ≤ w + 1)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    {p : Fin (3 * (w + 2))} (hp : p ≠ pos k 0)
    (op : Bool → Bool → Bool) (b : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0) (fun z => op (z (pos k 0)) (xor b (z p)))
      (maxLowResidual F k l)) (l : Fin (w+1)) {v : BF (3 * (w+2))}
    (hv : IndepOf (pos k 0) v) (gate : Bool → Bool → Bool) :
    maxLowResidual F k l ≠ fun z => gate (op (z (pos k 0)) (xor b (z p))) (v z) := by
  apply maxLowResidual_no_toggle_gate hF k l
    (g := fun z => op (z (pos k 0)) (xor b (z p))) _ hv gate
  intro z
  simpa [upd_ne hp] using lastTop_literal_mask_columns hw hF k hp op b hg (xor b (z p))
end SortVsCheck
