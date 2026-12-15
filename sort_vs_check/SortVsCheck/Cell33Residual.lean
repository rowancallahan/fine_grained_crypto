module

public import SortVsCheck.Cell33Readers

/-! # The width-two and width-one residuals at the seven-class bound -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- The nontrivial classes of a family, represented by their normal forms. -/
noncomputable def residualClasses {n : ℕ} (S : Finset (BF n)) : Finset (BF n) :=
  (S.image norm).filter (fun f => ¬Triv f)

/-- The three required output classes for sorting three one-bit keys. -/
noncomputable def oneBitOutputClasses : Finset (BF 3) :=
  {norm (thr 3 1), norm (thr 3 2), norm (thr 3 3)}

private theorem residualClass_mem {n : ℕ} {S : Finset (BF n)} {f : BF n}
    (hf : IsWire S f) (ht : ¬Triv f) : norm f ∈ residualClasses S :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hf.resolve_left (fun h => ht (atom_triv h))),
    fun h => ht (triv_norm.mp h)⟩

private theorem oneBit_threshold_wires {T : Finset (BF 3)}
    {G : (Fin 3 → Bool) → Fin 3 → Bool} (hG : IsSort (n := 3) (w := 1) G)
    (hW : ∀ p, IsWire T (fun z => G z p)) :
    ∀ k, 1 ≤ k → k ≤ 3 → IsWire T (thr 3 k) := by
  intro k hk1 hk3
  let p : Fin 3 := pos (n := 3) (w := 1) ⟨3 - k, by omega⟩ 0
  have he : thr 3 k = fun z => G z p := by
    funext y
    have hemb : emb 3 0 y = y := by
      funext q
      obtain ⟨i, j, rfl⟩ := pos_surjective (n := 3) (w := 1) q
      have hj : j = Fin.last 0 := Subsingleton.elim _ _
      subst j
      have hpos : pos (w := 1) i (Fin.last 0) = i := Fin.ext (by simp [pos])
      simp only [emb, ofKeys_pos]
      change y i = y (pos i (Fin.last 0))
      rw [hpos]
    conv_rhs => rw [← hemb]
    dsimp only [p]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, hG.eval_emb]
    simp only [thr, decide_true, Bool.true_and]
    have := weight_le y
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  rw [he]
  exact hW p

private theorem oneBitOutputClasses_card : oneBitOutputClasses.card = 3 := by
  classical
  have ne12 : norm (thr 3 1) ≠ norm (thr 3 2) := by
    intro h
    have e := congrFun h ![true, false, false]
    change true = false at e
    contradiction
  have ne13 := norm_or_ne_and 1
  have ne23 : norm (thr 3 2) ≠ norm (thr 3 3) := by
    intro h
    have e := congrFun h ![true, true, false]
    change true = false at e
    contradiction
  simp [oneBitOutputClasses, ne12, ne13, ne23]

/-- Every seven-loss one-bit residual of a 13-class family has exactly six nontrivial classes.
Three are the required output thresholds and three are auxiliary classes. Any straight-line
subfamily retaining the output wires must retain the entire set of nontrivial classes. -/
theorem sevenLoss_oneBit_classes {S : Finset (BF 6)} {T : Finset (BF 3)}
    {G : (Fin 3 → Bool) → Fin 3 → Bool} (hS : N S = 13)
    (hG : IsSort (n := 3) (w := 1) G) (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => G z p)) (hLoss : N T + 7 ≤ N S) :
    N T = 6 ∧ oneBitOutputClasses ⊆ residualClasses T ∧
    (residualClasses T \ oneBitOutputClasses).card = 3 ∧
    ∀ U : Finset (BF 3), U ⊆ T → SL U →
      (∀ p, IsWire U (fun z => G z p)) → residualClasses U = residualClasses T := by
  have hthr := oneBit_threshold_wires hG hW
  have hB := sl_three T hT hthr
  have hN : N T = 6 := by omega
  have hsub : oneBitOutputClasses ⊆ residualClasses T := by
    intro f hf
    simp only [oneBitOutputClasses, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact residualClass_mem (hthr 1 (by decide) (by decide)) (or_not_triv 1)
    · exact residualClass_mem (hthr 2 (by decide) (by decide)) (thr2_not_triv 0)
    · exact residualClass_mem (hthr 3 (by decide) (by decide)) (and_not_triv 1)
  refine ⟨hN, hsub, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, oneBitOutputClasses_card]
    change N T - 3 = 3
    omega
  · intro U hUT hU hu
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.filter_subset_filter _ (Finset.image_subset_image hUT)
    · change N T ≤ N U
      rw [hN]
      exact sl_three U hU (oneBit_threshold_wires hG hu)

/-- A 13-class width-two sorter cannot lose eight classes in a peel. The largest loss
on one top fixing is exactly three, and a seven-loss peel exists. -/
theorem extremal_three_two {S : Finset (BF (3 * (0 + 2)))}
    {F : (Fin (3 * (0 + 2)) → Bool) → Fin (3 * (0 + 2)) → Bool}
    (hF : IsSort F) (hSL : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (hS : N S = 13) :
    ¬Peel 3 0 8 S ∧ NoKill4 (w := 0) S ∧
    (∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) = 10) ∧
    Peel 3 0 7 S := by
  have hNo : ¬Peel 3 0 8 S := by
    rintro ⟨T, G, hG, hT, hV, hN⟩
    have hB := BlockZero.sl_one_bit_better (n := 3) (by decide) hG hT hV
    omega
  have hNo4 : NoKill4 (w := 0) S :=
    fun i c hk => hNo (claimB8_kill hF hSL hW i c hk)
  refine ⟨hNo, hNo4, ?_, peel_seven_of_theta cell33Theta hF hSL hW⟩
  by_contra h
  apply hNo
  apply peel_eight_of_L8 l8Theta hF hSL hW
  intro i c hk
  have := hNo4 i c
  exact h ⟨i, c, by omega⟩

/-- The concrete all-zero top restriction has six or seven classes. If a single
zero fixing loses three classes, the concrete restriction has exactly six. -/
theorem extremal_three_two_zero {S : Finset (BF (3 * (0 + 2)))}
    {F : (Fin (3 * (0 + 2)) → Bool) → Fin (3 * (0 + 2)) → Bool}
    (hF : IsSort F) (hSL : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (hS : N S = 13) :
    let T := S.image (precomp (emb0n 3 1))
    6 ≤ N T ∧ N T ≤ 7 ∧
      (∀ i : Fin 3, N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S →
        N T = 6) := by
  let T := S.image (precomp (emb0n 3 1))
  have hV : ∀ p, IsWire T (fun z => lowSort F z p) := by
    intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    rw [lowSort_pos]
    exact isWire_cmp _ (emb0n_atom 3 1) (hW _)
  have lower : 6 ≤ N T :=
    BlockZero.sl_one_bit_better (n := 3) (by decide) hF.lowSort
      (sl_cmp _ (emb0n_atom 3 1) hSL) hV
  change 6 ≤ N T ∧ N T ≤ 7 ∧ (∀ i : Fin 3,
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S → N T = 6)
  have upper := layer (n := 3) (w := 0) (by decide) hF hSL hW
  change N T + 2 * 3 ≤ N S at upper
  refine ⟨lower, by omega, fun i hi => ?_⟩
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hb := base_two (w := 0) (by decide) hF hSL hW hab
  rw [zero_pair_eq S hR] at hb
  have hz : T = (S.image (precomp (zero (∅ : Finset (Fin 3))))).image
      (precomp (emb0n 3 1)) := by
    dsimp only [T]
    rw [Finset.image_image]
    congr 1
    funext f z
    change f (emb0n 3 1 z) = f (zero ∅ (emb0n 3 1 z))
    rw [zero_emb0n]
  have hcmp := N_cmp_le (emb0n 3 1) (emb0n_atom 3 1)
    (S.image (precomp (zero (∅ : Finset (Fin 3)))))
  rw [← hz] at hcmp
  omega

end SortVsCheck
