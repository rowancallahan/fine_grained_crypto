module

public import SortVsCheck.Phi
public import SortVsCheck.TwoKeyWidth

/-!
# `Φ` for two keys

**Proved unconditionally.**

* `phiBound_two_outputs : PhiBound 2 w (2 * w)`  (all `w`): the `2w` output classes of the two-key
  sorter are pairwise distinct and non-trivial, and each is a class of every family containing
  the outputs.  The rank part is not used.

**Proved: the width step** `phi_step_two`: `Φ(S|emb0) + 2 + (kerOn - 2) ≤ Φ(S)` (an instance of
`phi_restrict_abs`).

**Conditional (named Prop, OPEN).**

* `PhiKer3`: for every straight-line family `S ∋ outputs of sort2 (w+2)`, the kernel of
  `g ↦ g ∘ emb0` on `span (inputs, 1, non-output classes of S)` has dimension `≥ 3`.
* `phiBound_two_of_ker3 : PhiKer3 → PhiBound 2 w (3 * w - 1)` for `w ≥ 1`.

`PhiBase2` itself (`4w - 2`) is NOT reached: the slope-4 version of the kernel lemma is false on
optimal families (see `PhiKer3`), so single-bit-pair peeling cannot prove it.
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

/-! ### The outputs of the two-key sorter -/

section Outputs

variable {w : ℕ}

/-- The input with only bit `j` of key `0` set. -/
def pIn (w : ℕ) (j : Fin w) : Fin (2 * w) → Bool := fun p => decide (p = pos 0 j)

/-- The input with only bit `j` of key `1` set. -/
def qIn (w : ℕ) (j : Fin w) : Fin (2 * w) → Bool := fun p => decide (p = pos 1 j)

theorem sort2_pIn (j : Fin w) (i : Fin 2) (j' : Fin w) :
    sort2 w (pIn w j) (pos i j') = decide (i = 1 ∧ j' = j) := by
  have h0 : val (key (pIn w j) 1) = 0 := by
    apply val_eq_zero; intro l; simp [key, pIn, pos_eq_iff]
  have h1 : 0 < val (key (pIn w j) 0) := by
    apply val_pos (j := j); simp [key, pIn]
  rw [sort2_of_gt (by omega)]
  fin_cases i
  · simp [pIn, pos_eq_iff]
  · simp [pIn, pos_eq_iff]

theorem sort2_qIn (j : Fin w) (i : Fin 2) (j' : Fin w) :
    sort2 w (qIn w j) (pos i j') = decide (i = 1 ∧ j' = j) := by
  have h0 : val (key (qIn w j) 0) = 0 := by
    apply val_eq_zero; intro l; simp [key, qIn, pos_eq_iff]
  rw [sort2_of_le (by omega)]
  simp [qIn, pos_eq_iff]

theorem sort2_false (p : Fin (2 * w)) : sort2 w (fun _ => false) p = false := by
  rw [sort2_of_le (le_of_eq rfl)]

theorem sort2_out_ne {p p' : Fin (2 * w)} (h : p ≠ p') :
    norm (fun z => sort2 w z p) ≠ norm (fun z => sort2 w z p') := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  obtain ⟨i', j', rfl⟩ := pos_surjective p'
  intro he
  have hij : ¬ (i = i' ∧ j = j') := fun ⟨a, b⟩ => h (by rw [a, b])
  rcases norm_eq_cases he with e | e
  · by_cases hi : i = 1
    · have := congrFun e (pIn w j)
      simp only [sort2_pIn] at this
      subst hi
      apply hij
      fin_cases i' <;> simp_all
    · by_cases hi' : i' = 1
      · have := congrFun e (pIn w j')
        simp only [sort2_pIn] at this
        subst hi'
        apply hij
        fin_cases i <;> simp_all
      · have h0 : i = 0 := by omega
        have h0' : i' = 0 := by omega
        subst h0; subst h0'
        have hjj : j ≠ j' := fun x => hij ⟨rfl, x⟩
        exact (out_zero_distinct (n := 1) (F := sort2 w) (by omega) (isSort_sort2 w) hjj) he
  · have := congrFun e (fun _ => false)
    simp [sort2_false] at this

theorem sort2_out_nontriv (p : Fin (2 * w)) : ¬Triv (fun z => sort2 w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  by_cases hi : i = 0
  · subst hi
    exact out_zero_nontriv (n := 1) (F := sort2 w) (by omega) (isSort_sort2 w) j
  · have h1 : i = 1 := by omega
    subst h1
    intro hT
    have hA := sort2_false (w := w) (pos 1 j)
    have hP : sort2 w (pIn w j) (pos 1 j) = true := by rw [sort2_pIn]; simp
    have hQ : sort2 w (qIn w j) (pos 1 j) = true := by rw [sort2_qIn]; simp
    rcases hT with ⟨b, hb⟩ | ⟨t, b, hb⟩
    · have e1 := congrFun hb (fun _ => false)
      have e2 := congrFun hb (pIn w j)
      simp only [hA] at e1
      simp only [hP] at e2
      rw [← e1] at e2; exact Bool.noConfusion e2
    · have e1 := congrFun hb (fun _ => false)
      have e2 := congrFun hb (pIn w j)
      have e3 := congrFun hb (qIn w j)
      simp only [hA] at e1
      simp only [hP] at e2
      simp only [hQ] at e3
      cases b
      · simp only [pIn, qIn] at e2 e3
        have a1 : t = pos 0 j := by simpa using e2.symm
        have a2 : t = pos 1 j := by simpa using e3.symm
        rw [a1] at a2
        have := (pos_eq_iff.1 a2).1
        exact absurd this (by decide)
      · simp at e1

theorem card_outClasses_sort2 : (outClasses (sort2 w)).card = 2 * w := by
  unfold outClasses
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro p p' h
  by_contra hne
  exact sort2_out_ne hne h

theorem outClasses_sort2_subset_outIn {S : Finset (BF (2 * w))}
    (hW : ∀ p, IsWire S (fun z => sort2 w z p)) :
    outClasses (sort2 w) ⊆ outIn S (outClasses (sort2 w)) := by
  intro a ha
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ha
  refine Finset.mem_filter.2 ⟨?_, fun h => sort2_out_nontriv p (triv_norm.1 h), ha⟩
  rcases hW p with h | h
  · exact absurd (atom_triv h) (sort2_out_nontriv p)
  · exact Finset.mem_image.2 ⟨_, h, rfl⟩

/-- **Unconditional.**  `Φ ≥ 2w` for two keys: the `2w` output classes are distinct and
non-trivial. -/
theorem phiBound_two_outputs (w : ℕ) : PhiBound 2 w (2 * w) := by
  intro S F hF _ hW
  obtain rfl := hF.eq_sort2
  have h1 := Finset.card_le_card (outClasses_sort2_subset_outIn hW)
  rw [card_outClasses_sort2] at h1
  unfold Phi
  omega

end Outputs

/-! ### The width step (conditional on the kernel lemma) -/

section Step

variable {w : ℕ}

theorem precomp_emb0_out_succ (i : Fin 2) (l : Fin (w + 1)) :
    precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i l.succ)) =
      fun y => sort2 (w + 1) y (pos i l) := by
  funext y; exact sort2_emb0 (w + 1) y i l

theorem precomp_emb0_out_zero (i : Fin 2) :
    precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i 0)) = fun _ => false := by
  funext y
  fin_cases i
  · simp only [precomp]
    exact (sort2_top0 (w := w + 1) (emb0 (w + 1) y)).trans (by simp)
  · simp only [precomp]
    exact (sort2_top1 (w := w + 1) (emb0 (w + 1) y)).trans (by simp)

theorem isWire_sort2_emb0 {S : Finset (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) (p : Fin (2 * (w + 1))) :
    IsWire (S.image (precomp (emb0 (w + 1)))) (fun z => sort2 (w + 1) z p) := by
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  have e : (fun z => sort2 (w + 1) z (pos i l)) =
      precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i l.succ)) := by
    rw [precomp_emb0_out_succ]
  rw [e]
  exact isWire_cmp _ (emb0_atom (w + 1)) (hW _)

/-- **Proved width step.**  Peeling the top bit pair: `Φ(S|) + 2 + (kerOn - 2) ≤ Φ(S)`. -/
theorem phi_step_two {S : Finset (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    Phi (S.image (precomp (emb0 (w + 1)))) (outClasses (sort2 (w + 1))) + 2 +
        (kerOn (emb0 (w + 1)) (usp S (outClasses (sort2 (w + 2)))) - 2) ≤
      Phi S (outClasses (sort2 (w + 2))) := by
  let D : Finset (BF (2 * (w + 2))) :=
    {norm (fun z => sort2 (w + 2) z (pos 0 0)), norm (fun z => sort2 (w + 2) z (pos 1 0))}
  have hDcard : D.card = 2 := by
    apply Finset.card_pair
    exact sort2_out_ne (by simp [pos_eq_iff])
  have key := phi_restrict_abs (S := S) (O := outClasses (sort2 (w + 2)))
    (O' := outClasses (sort2 (w + 1))) (emb0 (w + 1)) D
    (emb0_atom (w + 1)) ?_ ?_ ?_ ?_ ?_
  · rw [hDcard] at key
    unfold rankLoss at key
    have h2 : 2 * (w + 2) - 2 * (w + 1) = 2 := by omega
    rw [h2] at key
    exact key
  · intro q
    obtain ⟨i, l, rfl⟩ := pos_surjective q
    exact ⟨pos i l.succ, fun z => by simp [emb0_succ]⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    refine ⟨norm (fun z => sort2 (w + 2) z (pos i l.succ)),
      Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [norm_cmp_norm, precomp_emb0_out_succ]
  · intro o ho
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    cases l using Fin.cases with
    | zero =>
      exact Or.inl ((triv_precomp_norm _ _).2 (by
        rw [precomp_emb0_out_zero]; exact Or.inl ⟨false, rfl⟩))
    | succ l =>
      refine Or.inr (Finset.mem_image.2 ⟨pos i l, Finset.mem_univ _, ?_⟩)
      rw [norm_cmp_norm, precomp_emb0_out_succ]
  · intro o ho hT
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ho
    rcases hW p with h | h
    · exact absurd (triv_norm.2 (atom_triv h)) hT
    · exact Finset.mem_image.2 ⟨_, h, rfl⟩
  · intro d hd
    have hd' : ∀ i : Fin 2, d = norm (fun z => sort2 (w + 2) z (pos i 0)) → d ∈ outClasses (sort2 (w + 2)) ∧
        ¬Triv d ∧ Triv (precomp (emb0 (w + 1)) d) := by
      intro i hi
      subst hi
      refine ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩,
        fun h => sort2_out_nontriv _ (triv_norm.1 h), ?_⟩
      exact (triv_precomp_norm _ _).2 (by rw [precomp_emb0_out_zero]; exact Or.inl ⟨false, rfl⟩)
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h
    · exact hd' 0 h
    · exact hd' 1 h

/-- **OPEN (named, conditional).**  For every straight-line family containing the outputs of the
two-key sorter on `w + 2` bits, the kernel of `g ↦ g ∘ emb0` on
`span (inputs, 1, non-output classes)` has dimension at least `3` (two of these are the dying input
coordinates; one more must come from a non-output wire).

The analogous statement with `4` is FALSE: on the stored optimal families `opt_2_2` and
`sa_2_3_b` (`data/keyfix`) the kernel has dimension exactly `3` (and `Φ(S|emb0) = 3`, `7`, i.e. the
restricted family is not optimal, so the drop is only `3`; the same happens when the bottom bit
pair is fixed).  Hence a slope-4 induction on `w` by peeling one bit pair cannot prove `PhiBase2`;
slope 3 is what this lemma would give. -/
def PhiKer3 : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
      3 ≤ kerOn (emb0 (w + 1)) (usp S (outClasses (sort2 (w + 2))))

/-- Under `PhiKer3`, each width step costs `3`. -/
theorem phiBound_succ_of_ker (hK : PhiKer3) {w B : ℕ} (h : PhiBound 2 (w + 1) B) :
    PhiBound 2 (w + 2) (B + 3) := by
  intro S F hF hS hW
  obtain rfl := hF.eq_sort2
  have h1 := phi_step_two hW
  have h2 := hK w S hS hW
  have h3 := h (S.image (precomp (emb0 (w + 1)))) (sort2 (w + 1)) (isSort_sort2 _)
    (sl_cmp _ (emb0_atom (w + 1)) hS) (isWire_sort2_emb0 hW)
  omega

/-- **Conditional.**  `PhiKer3` implies `Φ ≥ 3w - 1` for two keys, `w ≥ 1`
(weaker than `PhiBase2 : Φ ≥ 4w - 2`). -/
theorem phiBound_two_of_ker3 (hK : PhiKer3) {w : ℕ} (hw : 1 ≤ w) : PhiBound 2 w (3 * w - 1) := by
  have key : ∀ k : ℕ, PhiBound 2 (k + 1) (3 * (k + 1) - 1) := by
    intro k
    induction k with
    | zero => simpa using phiBound_two_outputs 1
    | succ k ih =>
      have := phiBound_succ_of_ker hK ih
      exact phiBound_mono (by omega) this
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  exact key k

end Step

end SortVsCheck
